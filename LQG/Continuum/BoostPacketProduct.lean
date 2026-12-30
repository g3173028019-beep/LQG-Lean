import LQG.Continuum.BoostStrandPath
/-! Combining the actual finite product of normalized, stationary
strand functions retains its true quadratic derivative as the sum over
spins with multiplicities; no independence of a lattice measure is used. -/
noncomputable section
open Finset
open scoped BigOperators
namespace LQG.Continuum.BoostJet
def UnitJet (f:ℝ→ℂ) (z:ℂ):Prop:=∃P:Path, P.val=f ∧ P.val 0=1 ∧ P.v 0=0 ∧ P.a 0=z
theorem unit_one:UnitJet (fun _=>1) 0:=by refine ⟨Path.phase 0,?_,?_,?_,?_⟩ <;> simp [Path.phase]
theorem unit_mul {f g:ℝ→ℂ} {a b:ℂ} (p:UnitJet f a) (q:UnitJet g b):
    UnitJet (fun t=>f t*g t) (a+b):=by
  obtain ⟨P,rfl,p0,p1,p2⟩:=p;obtain ⟨Q,rfl,q0,q1,q2⟩:=q
  refine ⟨P.combine Q,rfl,?_,?_,?_⟩ <;> simp [Path.combine,p0,p1,p2,q0,q1,q2]
theorem unit_pow {f:ℝ→ℂ} {a:ℂ} (p:UnitJet f a) (d:ℕ):UnitJet (fun t=>f t^d) ((d:ℂ)*a):=by
  induction d with
  | zero=>simpa using unit_one
  | succ d ih=>simpa [pow_succ,add_mul] using unit_mul ih p
theorem unit_prod {I:Type*} (s:Finset I) (f:I→ℝ→ℂ) (a:I→ℂ) (p:∀i∈s,UnitJet (f i) (a i)):
    UnitJet (fun r=>∏i∈s,f i r) (∑i∈s,a i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using unit_one
  | insert i s h ih=>simpa [h] using unit_mul (p i (by simp)) (ih (fun j hj=>p j (by simp [hj])))
def weightedMix {I:Type*} (s:Finset I) (w:I→ℂ) (p:I→Path):Path where
  val r:=∑i∈s,w i*(p i).val r
  v r:=∑i∈s,w i*(p i).v r
  a r:=∑i∈s,w i*(p i).a r
  d r:=HasDerivAt.fun_sum (fun i _=>((p i).d r).const_mul _)
  dd r:=HasDerivAt.fun_sum (fun i _=>((p i).dd r).const_mul _)
#print axioms unit_prod
end LQG.Continuum.BoostJet
