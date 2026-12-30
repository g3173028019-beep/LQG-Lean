import LQG.Geometry.ALM2015CollectiveSpinMagneticData
namespace LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
theorem trueOrthogonalNorms :
    (List.range 6).all (fun i => (List.range 6).all (fun j =>
      dot 7 (getP i) (getP j)==(if i=j then pnorm[i]! else 0))) = true := by decide

theorem rootTargetNorms : (dot 8 root root,dot 8 target target)=(48,216) := by decide
/-- R_even = [[400C, -80 sqrt(2C(4C-3))], [..., 176(4C-3)]].
    The squared root off-diagonal is cleared exactly.
    For integer doubled collective spin n≥2, let c4=n(n+2)=4C.
    Then R_even−16C I has first principal minor 96*c4,
    lower-right 172*c4−528 and offdiag squared 3200*c4*(c4−3).
    Its determinant is c4*(13312*c4−41088)>0.
    This arithmetic lemma is unbounded in n. -/
def c4 (n : Nat) : Nat := n*(n+2)
theorem c4AtLeastEight (n : Nat) (h : 2≤n) : 8≤c4 n := by
  have hh : 2*4≤n*(n+2) := Nat.mul_le_mul h (by omega)
  exact hh

theorem minor1Positive (n : Nat) (h : 2≤n) : 0<96*c4 n := by
  have hh:=c4AtLeastEight n h
  omega

theorem minor2Positive (n : Nat) (h : 2≤n) :
    528<172*c4 n := by
  have hh:=c4AtLeastEight n h
  omega

theorem determinantFactorPositive (n : Nat) (h : 2≤n) :
    41088<13312*c4 n := by
  have hh:=c4AtLeastEight n h
  omega

/-- The determinant coefficients come from exact symbolic
    multiplication, not a numerical spectral test. -/
theorem determinantLinearCoefficients :
  ((96*172-3200 : Int),(3200*3-96*528 : Int)) = ((13312 : Int),(-41088 : Int)) := by decide

#print axioms determinantFactorPositive
end LQG.Geometry.ALM2015UnboundedCollectiveSpinVacuum
