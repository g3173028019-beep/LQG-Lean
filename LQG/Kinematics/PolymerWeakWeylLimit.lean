import LQG.Kinematics.PolymerChargeOverlap
/-! Uniform finite-packet approximation extends the charge-difference
selection rule to *all* matrix elements on the Hilbert completion.
We expose the two Hilbert inputs (density and the ordinary triangle/
Cauchy-Schwarz estimate) rather than assuming a countable exceptional set
or continuity of this physically discontinuous Weyl representation. -/
namespace LQG.Kinematics.Polymer
open Lean.Grind Std
variable {O K C R H:Type} [CommRing K] [CommRing C]
 [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
 [DecidableEq O]
structure Completion (s:Matter.Scalars C) (t:O→K) (U:K→O→O) (H R:Type)
 [LE R] [LT R] [CommRing R] where
 norm:H→R
 size:C→R
 zer:size 0=0
 pos:∀u,0≤norm u
 coefficient:H→K→H→C
 /-- For finite truncations p,q within d of v,w, the usual two-term
 bound is d∥w∥ + (∥v∥+d)d, uniformly over *all* unitary shifts.
 Dense finite functions supply p,q for every positive d. -/
 approx:∀v w d,0<d→∃p q:List (O×C),∀a,
   size (coefficient v a w)≤size (amplitude s U p q a)+d*(norm v+norm w+d)

variable {s:Matter.Scalars C} {t:O→K} {U:K→O→O} (add:∀z o,t (U z o)=t o+z)
variable (h:Completion s t U H R)
include add in
theorem vanish_cofinite (v w:H) (ε:R) (positive:0<ε):∃D:List K,∀a,a∉D→
 h.size (h.coefficient v a w)<ε:=by
 let M:=h.norm v+h.norm w+1
 have m0:0<M:=by dsimp [M];have a:=h.pos v;have b:=h.pos w;grind
 let d:=ε*(2*(M+ε))⁻¹
 have dpos:0<d:=OrderedRing.mul_pos positive (Field.IsOrdered.inv_pos_iff.mpr (by grind))
 have nz:2*(M+ε)≠0:=by grind
 have iv:=Field.mul_inv_cancel nz
 have den:d*(2*(M+ε))=ε:=by dsimp [d];grind
 have small:d<1:=by
   apply Classical.byContradiction;intro q;have non:0≤d-1:=by grind
   have bad:=OrderedRing.mul_nonneg non (show 0≤2*(M+ε) by grind);grind
 have gain:=OrderedRing.mul_pos dpos (show 0<2*(M+ε)-(h.norm v+h.norm w+d) by dsimp [M] at *;grind)
 obtain ⟨p,q,helper⟩:=h.approx v w d dpos
 refine ⟨diffs t p q,?_⟩;intro a away
 have b:=helper a;rw [off_support s t U add p q a away,h.zer] at b;grind
include add in
theorem every_distinct (z:Nat→K) (inj:∀i j,z i=z j→i=j) (v w:H) (ε:R) (p:0<ε):
 ∃N,∀n,N≤n→h.size (h.coefficient v (z n) w)<ε:=by
 obtain ⟨D,small⟩:=vanish_cofinite add h v w ε p
 obtain ⟨M,av⟩:=eventually_away z inj D
 exact ⟨M,fun n hn=>small _ (av n hn)⟩
#print axioms vanish_cofinite
#print axioms every_distinct
end LQG.Kinematics.Polymer
