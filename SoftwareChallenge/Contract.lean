namespace SoftwareChallenge

inductive Guarantee where
  | everyTargetProved | programRunsProvedCode | assumesOnlyTestedWorldClaims
  | headlinesNotVacuous | statementIsOwners

inductive Claim where
  | kernelChecks | compiledAsDefined | toolsWork
  | externRuns | namesAreUnique | comparatorReplays
  | dependenciesGraded | agentsMeanWell | ownersStateNativesInWorld

inductive Rule where
  | statement | kill | witness | world | test
  | runs | pending
  | owned
  deriving BEq

def Rule.guarantee : Rule → Guarantee
  | .pending => .everyTargetProved
  | .runs => .programRunsProvedCode
  | .world | .test => .assumesOnlyTestedWorldClaims
  | .kill | .witness => .headlinesNotVacuous
  | .statement | .owned => .statementIsOwners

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
