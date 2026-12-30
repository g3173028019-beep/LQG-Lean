import LQG.Canonical.ChangingSpinInverseSweep
import LQG.Canonical.ChangingSpinAllWordGreen
/-! The input arrays of the inverse sweep are the actual normalized
changing-spin matrix weights; nonzero divisions are proved from the
Schur units and the exact rational numerator/denominator, not assumed
away by analytic continuation from a convenient frequency. -/
namespace LQG.Canonical.InverseSweep
open Lean.Grind Std ConeHP
variable {R K:Type} [Field R] [Field K] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem weight_ne_zero (J:RatLift R)(L:Lift R K)(s:Nat)(b:Bool):
    kw L (physicalRates J) s b≠0:=by
  let t:=ShellRates.rate s b
  have nz:t≠0:=Rat.ne_of_gt (ShellRates.all_positive s b)
  have rat:t*t⁻¹=1:=Rat.mul_inv_cancel t nz
  have unit:L.f (J.f t)*L.f (J.f t⁻¹)=1:=by
    rw [←L.mul,←J.times,rat,J.one,L.one]
  intro z;change L.f (J.f t)=0 at z
  rw [z,Semiring.zero_mul] at unit;grind

theorem all_positive_spins (J:RatLift R)(L:Lift R K)(shift:Nat→R)(y:R)(hy:0<y)(s h:Nat)(hs:0<s):
    let G:=scalar L ShellRates.next shift (physicalRates J) y
    replay (fun t=>upper L (shift t) y)
      (fun t=>kw L (physicalRates J) t true) (fun t=>kw L (physicalRates J) t false)
      (fun j=>G j 1) s h=G h s:=by
  let w:=fun t=>upper L (shift t) y
  let A:=fun t=>kw L (physicalRates J) t true;let B:=fun t=>kw L (physicalRates J) t false
  let G:=scalar L ShellRates.next shift (physicalRates J) y
  have hw(t:Nat)(b:Bool):0≤physicalRates J t b:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive t b))
  have nz(n t:Nat)(_ht:0<t):G n t≠0:=by
    have u:=schur_unit L ShellRates.next shift (physicalRates J) y hy hw n t
    change (_-_) *G n t=1 at u;intro z;rw [z,Semiring.mul_zero] at u;grind
  have st(n t:Nat):(w (t+2)-(A (t+2)*G n (t+3)+B (t+2)*G n (t+1)))*G (n+1) (t+2)=1:=by
    have p:ShellRates.next (t+2) true=t+3:=by simp [ShellRates.next,Nat.max_eq_right (show 2≤t+2 by omega)]
    have q:ShellRates.next (t+2) false=t+1:=by simp [ShellRates.next,Nat.max_eq_right (show 2≤t+2 by omega)]
    have u:=schur_unit L ShellRates.next shift (physicalRates J) y hy hw (n+1) (t+2)
    simp only [selfEnergy,p,q] at u;exact u
  exact correct w A B G nz (fun t _=> weight_ne_zero J L t true)
    (fun n=>WallTransfer.finite_relation J L shift y hy n) st s h hs

/-- The norm identity of the actual finite word column ensures
all of its diagonal Green values stay strictly away from zero at fixed
y>0, uniformly in cutoff. A quantitative lower bound survives a limit
even if the finite lower half-plane positivity becomes non-strict. -/
theorem lower_modulus (J:RatLift R)(L:Lift R K)(N:Magnitude K R)(shift:Nat→R)(y:R)(hy:0<y)
    (coord:∀p,N.norm (value L p)^2=size p)(wr:∀s b,N.norm (L.f (physicalRates J s b))=physicalRates J s b)
    (norm1:N.norm 1=1)(n s:Nat):
    let G:=scalar L ShellRates.next shift (physicalRates J) y
    1≤(N.norm (upper L (shift s) y)+(physicalRates J s true+physicalRates J s false)*y⁻¹)*N.norm (G n s):=by
  let v:=physicalRates J
  let w:=fun t=>upper L (shift t) y
  let G:=scalar L ShellRates.next shift v y
  let E:=selfEnergy ShellRates.next (kw L v) G
  have hw(t:Nat)(b:Bool):0≤v t b:=J.nn _ (Rat.le_of_lt (ShellRates.all_positive t b))
  have bound(k t:Nat):N.norm (G k t)≤y⁻¹:=by
    let p:=green ShellRates.next shift v y k t
    have e:=uniform_disk ShellRates.next shift v y hy hw k t
    change y^2*size p≤1 at e;rw [←coord] at e
    have r:y*N.norm (value L p)≤1:=by
      apply Classical.byContradiction;intro h
      have z:1<y*N.norm (value L p):=by grind
      have zz:=OrderedRing.mul_lt_mul_of_pos_right z (show 0<y*N.norm (value L p) by grind);grind
    have ypos:=Field.IsOrdered.inv_pos_iff.mpr hy
    have ii:=Field.inv_mul_cancel (Preorder.ne_of_gt hy)
    have sc:=OrderedRing.mul_le_mul_of_nonneg_left r (Preorder.le_of_lt ypos)
    rw [←Semiring.mul_assoc,ii,Semiring.one_mul,Semiring.mul_one] at sc;exact sc
  have e:E n s=0 ∨ ∃j,E n s=kw L v s true*G j (ShellRates.next s true)+kw L v s false*G j (ShellRates.next s false):=by
    cases n with | zero=>exact Or.inl rfl | succ j=>exact Or.inr ⟨j,rfl⟩
  have unit:(w s-E n s)*G n s=1:=schur_unit L ShellRates.next shift v y hy hw n s
  have z:=congrArg N.norm unit
  rw [N.product,norm1] at z
  have hNorm:N.norm (w s-E n s)≤N.norm (w s)+(v s true+v s false)*y⁻¹:=by
    rcases e with e|⟨j,e⟩
    · rw [e,show w s-0=w s by grind]
      have vp:0≤v s true+v s false:=by have t:=hw s true;have f:=hw s false;grind
      have bp:=OrderedRing.mul_nonneg vp (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hy));grind
    · have small:=N.triangle (kw L v s true*G j (ShellRates.next s true)) (kw L v s false*G j (ShellRates.next s false))
      rw [←e,N.product,N.product,show N.norm (kw L v s true)=v s true from wr s true,
        show N.norm (kw L v s false)=v s false from wr s false] at small
      have a:=OrderedRing.mul_le_mul_of_nonneg_left (bound j (ShellRates.next s true)) (hw s true)
      have b:=OrderedRing.mul_le_mul_of_nonneg_left (bound j (ShellRates.next s false)) (hw s false)
      have plus:=N.triangle (w s) (-(E n s));rw [N.neg] at plus
      rw [show w s-E n s=w s+ -(E n s) by grind];grind
  have scale:=OrderedRing.mul_le_mul_of_nonneg_right hNorm (N.nn (G n s))
  rw [z] at scale;exact scale
#print axioms weight_ne_zero
#print axioms all_positive_spins
#print axioms lower_modulus
end LQG.Canonical.InverseSweep
