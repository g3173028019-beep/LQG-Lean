import Mathlib.Analysis.InnerProductSpace.LinearPMap
/-! Graph-limit tests used for the unbounded graph-changing vertex.
The source pair s consists of genuine finite-core input/output vectors;
the tests are continuous in its two Hilbert coordinates. -/
namespace LQG.Canonical.CoreClosure
noncomputable section
open scoped InnerProductSpace
variable {K:Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
theorem extend {X:Type*} [TopologicalSpace X] {Y:Type*} [TopologicalSpace Y] [T2Space Y]
    (s:Set X)(V W:X→Y)(v:Continuous V)(w:Continuous W)(eq:Set.EqOn V W s):
    Set.EqOn V W (closure s):=closure_minimal eq (isClosed_eq v w)
theorem virial(s:Set (K×K))(S Z:K→L[ℂ]K)
    (eq:∀p∈s,inner ℂ p.2 (S p.1)-inner ℂ p.1 (S p.2)=inner ℂ p.1 (Z p.1)):
    ∀p∈closure s,inner ℂ p.2 (S p.1)-inner ℂ p.1 (S p.2)=inner ℂ p.1 (Z p.1):=by
  apply extend s (fun p=>inner ℂ p.2 (S p.1)-inner ℂ p.1 (S p.2)) (fun p=>inner ℂ p.1 (Z p.1))
  · fun_prop
  · fun_prop
  · exact fun _ h=>eq _ h
theorem same_pair(s:Set (K×K))(eq:∀p∈s,inner ℂ p.2 p.1=inner ℂ p.1 p.2):
    ∀p∈closure s,inner ℂ p.2 p.1=inner ℂ p.1 p.2:=by
  apply extend s (fun p=>inner ℂ p.2 p.1) (fun p=>inner ℂ p.1 p.2) <;>first | fun_prop | exact fun _ h=>eq _ h
theorem row(s:Set (K×K))(a b:K)(eq:∀p∈s,inner ℂ a p.2=inner ℂ b p.1):
    ∀p∈closure s,inner ℂ a p.2=inner ℂ b p.1:=by
  apply extend s (fun p=>inner ℂ a p.2) (fun p=>inner ℂ b p.1) <;> first | fun_prop | exact fun _ h=>eq _ h
#print axioms virial
end
end LQG.Canonical.CoreClosure
