// Inspect assertions through cvc5's public parser and Term API, before solving.
#include <cvc5/cvc5.h>
#include <cvc5/cvc5_parser.h>

#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>

namespace {

void printTerm(const cvc5::Term& term)
{
  std::cout << '(' << term.getKind() << ' ' << term.getSort();
  if (term.hasSymbol())
  {
    std::cout << ' ' << std::quoted(term.getSymbol());
  }
  else if (term.isBooleanValue())
  {
    std::cout << ' ' << std::boolalpha << term.getBooleanValue();
  }
  else if (term.isIntegerValue())
  {
    std::cout << ' ' << term.getIntegerValue();
  }
  for (const cvc5::Term& child : term)
  {
    std::cout << ' ';
    printTerm(child);
  }
  std::cout << ')';
}

}  // namespace

int main(int argc, char** argv)
{
  try
  {
    cvc5::TermManager tm;
    cvc5::Solver solver(tm);
    if (argc == 2 && std::string(argv[1]) == "--version")
    {
      std::cout << solver.getVersion() << '\n';
      return 0;
    }
    if (argc != 2)
    {
      throw std::runtime_error("usage: cvc5-terms FILE");
    }
    solver.setOption("safe-mode", "safe");
    solver.setOption("dump-proofs", "true");
    solver.setOption("check-proofs", "true");
    solver.setOption("dag-thresh", "0");

    cvc5::parser::InputParser parser(&solver);
    parser.setFileInput(cvc5::modes::InputLanguage::SMT_LIB_2_6, argv[1]);
    bool sawQuery = false;
    while (true)
    {
      auto command = parser.nextCommand();
      if (command.isNull())
      {
        break;
      }
      auto name = command.getCommandName();
      if (name == "check-sat")
      {
        if (sawQuery)
        {
          throw std::runtime_error("expected one check-sat");
        }
        sawQuery = true;
        continue;
      }
      if (sawQuery && name != "exit")
      {
        throw std::runtime_error("only exit may follow check-sat");
      }
      std::ostringstream output;
      command.invoke(&solver, parser.getSymbolManager(), output);
      if (output.str().rfind("(error", 0) == 0)
      {
        throw std::runtime_error(output.str());
      }
    }
    if (!sawQuery)
    {
      throw std::runtime_error("expected one check-sat");
    }
    for (const auto& term : solver.getAssertions())
    {
      printTerm(term);
      std::cout << '\n';
    }
    return 0;
  }
  catch (const std::exception& e)
  {
    std::cerr << e.what() << '\n';
    return 1;
  }
}
