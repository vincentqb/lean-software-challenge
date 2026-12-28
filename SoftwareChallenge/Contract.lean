module

@[expose] public section

namespace SoftwareChallenge

inductive Guarantee where
  | statementIsOwners | everyTargetProved | assumesOnlyTestedLaws
  | programRunsProvedCode | headlinesNotVacuous
  deriving BEq, Repr

inductive Claim where
  | baseIsOwners | toolsWork | dependenciesTrusted | agentsMeanWell
  | lawsHoldBeyondSamples | pureNativesAreFunctions | ownersMeanHeadlines | programEnds | nothingPanics
  deriving BEq, Repr

inductive Rule where
  | statement | kill | outside | runs | pending | owned | comparator
  deriving BEq, Repr

def nameOf {α : Type} [Repr α] (constructor : α) : String := ((reprStr constructor).splitOn ".").getLastD ""

end SoftwareChallenge
