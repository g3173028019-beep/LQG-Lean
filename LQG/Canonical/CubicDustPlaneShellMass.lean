import Std

/-! Off-center plane-orbit mass budget of the two original reference
matter prescriptions, with the cosmological background subtracted.
The quadratic loss is seen by actual HLL geometric meters in the
ordered regular graph two-jet limit. -/
namespace LQG.Canonical.CubicDustPlaneShellMass

/-- Six times the normalized toroid/plane mass. `u` is the normal
rate of the orbit ruler, w its orthonormal spatial gradient, L=Lambda. -/
def sixMass (b u w L : Rat) := 3*b*(u^2-w^2)-L*b^3
def sixMassDot (b u acc w wdot L : Rat) :=
  3*u*(u^2-w^2)+6*b*(u*acc-w*wdot)-3*L*b^2*u

/-- EXACT cancellation of the cosmological work; the remaining term
is determined by the actual material momentum flux. -/
theorem massBalance (b u acc w dw L : Rat)
    (radial : 2*b*acc+u^2-w^2=L*b^2) :
    sixMassDot b u acc w dw L = -6*b*w*dw := by
  unfold sixMassDot;grind

theorem boostInvariant (u w ch sh b L : Rat) (unit : ch^2-sh^2=1) :
    sixMass b (ch*u+sh*w) (sh*u+ch*w) L=sixMass b u w L := by
  unfold sixMass;grind

/-- Spacelike/timelike orbit gradient tests use the UNSUBTRACTED
gradient norm; restoring Lambda here matters away from zero Lambda. -/
theorem nullExpansions (b u w L : Rat) :
    3*b*((2*(u+w))*(2*(u-w))) = 4*sixMass b u w L+4*L*b^3 := by
  unfold sixMass;grind

/-- W=H' times a positive exposure integral, not the assumption that
H' itself is positive. This works on either side of a density crest. -/
theorem fluxSign (hp time : Rat) (tpos : 0<time) (h : hp≠0) :
    0<hp*(hp*time) := by
  by_cases u : 0<hp
  · have a:=Rat.mul_pos u tpos
    exact Rat.mul_pos u a
  · have v : 0< -hp := by grind
    have a:=Rat.mul_pos v tpos
    have b:=Rat.mul_pos v a
    grind

/-- Exact initial second jet and fixed-transverse-ruler calibration. -/
theorem launchJet (hp base differ : Rat) (cal : differ*base^2=hp^2) :
    2*(differ/2)*base^2=hp^2 := by grind

/-- Period-average rational coefficients for H=H*(1+cos/4).
Inputs are the exact first two Fourier averages, not point samples. -/
theorem cosineAverages (c cc ss h : Rat) (zc : c=0)
    (nc : 2*cc=1) (ns : 2*ss=1) :
    h^2*(1+c/2+cc/16)/2=33*h^2/64 ∧
    h^4*ss/16=h^4/32 ∧ h^4*ss/32=h^4/64 := by
  constructor <;> grind

#print axioms massBalance
#print axioms boostInvariant
#print axioms nullExpansions
#print axioms fluxSign
#print axioms cosineAverages
end LQG.Canonical.CubicDustPlaneShellMass
