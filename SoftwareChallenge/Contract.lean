module

@[expose] public section

namespace SoftwareChallenge

inductive Guarantee where
  | statementIsOwners | everyTargetProved | assumesOnlyTestedWorldClaims
  | programRunsProvedCode | headlinesNotVacuous
  deriving BEq, Repr

inductive Claim where
  | baseIsOwners | toolsWork | dependenciesTrusted | agentsMeanWell
  | nativesActAsClaimed | ownersMainIsRight | ownersMeanHeadlines | programEnds
  deriving BEq, Repr

inductive Rule where
  | statement | kill | world | runs | pending | owned | comparator
  deriving BEq, Repr

def nameOf {α : Type} [Repr α] (constructor : α) : String := ((reprStr constructor).splitOn ".").getLastD ""

end SoftwareChallenge
