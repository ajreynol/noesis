cmake_minimum_required(VERSION 3.16)
project(noesis_cvc5_terms LANGUAGES CXX)
find_package(cvc5 CONFIG REQUIRED)
add_executable(cvc5-terms terms.cpp)
target_compile_features(cvc5-terms PRIVATE cxx_std_17)
# Static cvc5 exports its transitive archives by linker name.
target_link_directories(cvc5-terms PRIVATE $<TARGET_FILE_DIR:cvc5::cvc5>)
target_link_libraries(cvc5-terms PRIVATE cvc5::cvc5 cvc5::cvc5parser)
