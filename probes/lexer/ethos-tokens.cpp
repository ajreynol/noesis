// Print the tokens ethos's own lexer reads from a file, one per line, escaped as
// noesis's `tokens` command escapes them. Exits 1 if the lexer refuses the file.
// Built against an ethos checkout by run.sh.
#include <unistd.h>

#include <csignal>
#include <iostream>
#include <string>

#include "input.h"
#include "lexer.h"

using namespace ethos;

static void printEscaped(const std::string& s)
{
  for (char c : s)
  {
    switch (c)
    {
      case '\\': std::cout << "\\\\"; break;
      case '\n': std::cout << "\\n"; break;
      case '\r': std::cout << "\\r"; break;
      case '\t': std::cout << "\\t"; break;
      default: std::cout << c;
    }
  }
  std::cout << '\n';
}

int main(int argc, char** argv)
{
  if (argc != 3)
  {
    std::cerr << "usage: ethos-tokens (--signature | --proof) FILE" << std::endl;
    return 2;
  }
  std::string mode = argv[1];
  if (mode != "--signature" && mode != "--proof")
  {
    std::cerr << "usage: ethos-tokens (--signature | --proof) FILE" << std::endl;
    return 2;
  }
  // ethos reports a lexical error and aborts. Exit quietly instead, so that no
  // crash handler is started for each refused file.
  std::signal(SIGABRT, [](int) { _exit(1); });
  // As ethos's parser makes it (src/parser.cpp): a signature lexes `eo::` names.
  bool sig = mode == "--signature";
  Lexer lex(false, sig, sig);
  std::unique_ptr<Input> in = Input::mkFileInput(argv[2]);
  lex.initialize(in.get(), argv[2]);
  for (;;)
  {
    Token t = lex.nextToken();
    if (t == Token::EOF_TOK)
    {
      return 0;
    }
    if (t == Token::UNTERMINATED_QUOTED_SYMBOL
        || t == Token::UNTERMINATED_STRING_LITERAL)
    {
      std::cerr << argv[2] << ": unterminated" << std::endl;
      return 1;
    }
    printEscaped(lex.tokenStr());
  }
}
