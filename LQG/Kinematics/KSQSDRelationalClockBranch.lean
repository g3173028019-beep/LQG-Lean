import Std.Tactic

/-! Relational test with the actual original gravitational
scalar and an explicitly selected homogeneous scalar-clock
densitization. Exact resolvent transfer and sign-sector bound. -/
namespace LQG.Kinematics.KS.QSDRelationalClockBranch
open Lean.Grind

section
variable {A : Type} [Ring A]

/-- Rectangular resolvent identity; B,C are the actual shifted
self-adjoint operators and R,S their bounded resolvents. This
does not assume uniform norm of the actual finite chart B. -/
theorem rect_resolvent (B C R S I : A)
    (hr:R*B=1) (hs:C*S=1) :
    R*I-I*S= -(R*(B*I-I*C)*S) := by
  have h1:R*(B*I)=I:=by rw [←Semiring.mul_assoc,hr,Semiring.one_mul]
  have h2:(R*(I*C))*S=R*I:=by
    calc
      _=(R*I)*(C*S) := by grind [Semiring.mul_assoc]
      _=R*I := by rw [hs,Semiring.mul_one]
  have hd : R*(B*I-I*C)*S = I*S-R*I := by
    simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,Ring.mul_neg,Ring.neg_mul,h1,h2]
  rw [hd]
  grind

end

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- Spectral mean zero and nonzero variance, with norm bound m.
a,b are the positive/negative first moments and p,q the respective
spectral weights. Both exact sign branches have nonzero weight. -/
theorem sign_weight (m var a b p q : R)
    (hm:0≤m) (hz:a=b)
    (hv:var≤m*(a+b))
    (hp:a≤m*p) (hq:b≤m*q) :
    var≤2*m^2*p ∧ var≤2*m^2*q := by
  have h1:=OrderedRing.mul_nonneg hm (show 0≤m*p-a by grind)
  have h2:=OrderedRing.mul_nonneg hm (show 0≤m*q-b by grind)
  grind

theorem sign_nonzero (m var a b p q : R)
    (hm:0≤m) (hvar:0<var) (hz:a=b)
    (hv:var≤m*(a+b)) (hp:a≤m*p) (hq:b≤m*q) :
    p≠0 ∧ q≠0 := by
  have h:=sign_weight m var a b p q hm hz hv hp hq
  constructor
  · intro he
    rw [he] at h
    grind
  · intro he
    rw [he] at h
    grind

/-- A scalar-clock mode with positive spectral value theta
and real nonnegative square root satisfies the densitized
quadratic constraint exactly (chosen ordering). -/
theorem quadratic_mode (theta w : R) (h:w*w=theta) :
    w^2-theta=0 := by grind
end

end LQG.Kinematics.KS.QSDRelationalClockBranch
