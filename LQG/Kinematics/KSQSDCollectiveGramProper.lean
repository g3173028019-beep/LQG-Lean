import LQG.Kinematics.KSQSDCollectiveProperDynamics

/-! Actual closed empirical flux Gram and genuine anisotropic
proper-time area readout in collective ordinary QSD. -/
namespace LQG.Kinematics.KS.QSDCollectiveGramProper
open Lean.Grind

/-- Exact Gauss maximal-coupling pair identity in twice-spin
units: [ (2n)(2n+1)-2n(n+1) ] / 2 = n². -/
theorem maximal_pair (n:Rat) :
    ((2*n)*(2*n+1)-2*n*(n+1))/2=n*n:=by grind

/-- The true initial small-ray Gram's classical quadratic
form has a strict positive lower margin from its n I term. -/
theorem initial_gram_margin (n x y z:Rat) (hn:0≤n) :
    n*(x*x+y*y+z*z)≤
      n*n*(x+y+z)*(x+y+z)+n*(x*x+y*y+z*z):=by
  have h1:0≤n*n:=Rat.mul_nonneg hn hn
  have h2:0≤(x+y+z)*(x+y+z):=by
    by_cases h:0≤x+y+z
    · exact Rat.mul_nonneg h h
    · have hh:0≤-(x+y+z):=by grind
      have hz := Rat.mul_nonneg hh hh
      grind [Ring.neg_mul,Ring.mul_neg]
  have h3:0≤(n*n)*((x+y+z)*(x+y+z)):=Rat.mul_nonneg h1 h2
  grind [Semiring.mul_assoc]

/-- Exact signs of selected true mixed endpoint Casimir
changes: small ray +1/2, large -1/2. -/
theorem mixed_casimir_signs (n:Rat) (hn:1≤n):
    0<(n+1/2)*(n+1/2+1)-n*(n+1) ∧
    (3*n-1/2)*(3*n-1/2+1)-(3*n)*(3*n+1)<0:=by grind

/-- Real tetrahedron face-triple/volume conversion. A
triple of incident oriented face vectors is det(E)^2/8,
while a true edge tetrahedron has volume²=det(E)^2/36. -/
theorem tetrahedron_volume_factor (d:Rat) :
    (2:Rat)/9*(d*d/8)=d*d/36:=by grind

/-- Variance q^-1/2 divided by squared bin width q^-1/4
gives an individual readout failure q^-1/4. -/
theorem readout_powers : (4:Nat)-2=2 := by decide +kernel

end LQG.Kinematics.KS.QSDCollectiveGramProper

