namespace SoftwareChallenge

inductive Rule where
  | statement | kill | witness | world | test
  | runs | builds | pending
  | owned
  deriving BEq

structure Problem where
  rule : Rule
  place : String
  what : String
  why : String
  fix : String
  next : String

def Problem.render (problem : Problem) : String :=
  s!"{problem.place}: {problem.what}, {problem.why}. {problem.fix}, then run `{problem.next}`."

end SoftwareChallenge
