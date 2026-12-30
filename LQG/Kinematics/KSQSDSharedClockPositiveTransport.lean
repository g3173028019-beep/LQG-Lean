import Std.Tactic

/-! Arithmetic and noncommuting identities used in the all-angular
positive-frequency transport witness for a shared homogeneous scalar
clock on a finite family of disjoint original QSD stars. -/
namespace LQG.Kinematics.KS.QSDSharedClockPositiveTransport
open Lean.Grind

section
variable {A : Type} [Ring A]

/-- A different true star is in the commutant of the observed inner
area. Adding it changes the spectral sign gate, not the squared-clock
commutator whose vacuum-to-one-arc matrix element is measured. -/
theorem spectator_commutator (L S X : A) (h : S*X=X*S) :
    (L+S)*X-X*(L+S)=L*X-X*L := by
  simp only [Semiring.left_distrib,Semiring.right_distrib]
  grind

/-- The exact decomposition used for the two-resolvent error; the
comparison resolvent is scalar but this algebra need not assume it. -/
theorem resolvent_error (R r C : A) :
    R*C*R-r*C*r=(R-r)*C*R+r*C*(R-r) := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.neg_mul,Ring.mul_neg,Semiring.mul_assoc]
  grind

end
section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- A nonzero variance and a zero first moment force uniform
one-star spectral mass on a strictly positive interval. All variables
are unnormalised to avoid deciding a real spectral measure in Lean. -/
theorem root_band_mass (var M posmass posfirst a : R)
    (v : var ≤ 2*M*posfirst) (hm : 0 ≤ M)
    (hfirst : posfirst ≤ a+M*posmass) (ha : 4*M*a=var) :
    var ≤ 4*M^2*posmass := by
  have h:=OrderedRing.mul_nonneg hm (show 0≤a+M*posmass-posfirst by grind)
  grind

theorem joint_clock_gap (localEnergy reserve lower M : R)
    (hl : -M ≤ localEnergy) (hs : lower ≤ reserve) (h : M<lower) :
    0 < reserve+localEnergy := by grind

/-- If u=sqrt(s), v=sqrt(s-M), then
    (u-v)(u+v)=M. This gives the finite spectral-root correction. -/
theorem root_gap_factor (u v s M : R) (hu : u^2=s) (hv : v^2=s-M) :
    (u-v)*(u+v)=M := by grind

theorem resolvent_scalar_norm_difference (r e : R) :
    (r+e)^2-r^2=e*(r+e)+r*e := by grind

/-- Squared-clock current of the two relative-phase preparations differs
by sign. This lower estimate is on the positive square-root rate,
after multiplying by 2 sqrt(s) / sqrt(number of stars). -/
theorem two_signed_drifts (plus minus c err : R)
    (hp : c ≤ plus+err) (hm : minus ≤ -c+err)
    (he : 2*err ≤ c) : c ≤ 2*plus ∧ 2*minus ≤ -c := by grind

theorem common_initial_contrast (vac one cross : R) (h : cross=0) :
    vac+one+cross=vac+one-cross := by grind

theorem finite_time_contrast (drift bound t initial final : R)
    (h : initial+drift*t ≤ final+bound*t^2)
    (ht : 0≤t) (margin : 2*bound*t ≤ drift) :
    drift*t ≤ 2*(final-initial) := by
  have hpos:=OrderedRing.mul_nonneg ht
    (show 0≤drift-2*bound*t by grind)
  grind

end
end LQG.Kinematics.KS.QSDSharedClockPositiveTransport
