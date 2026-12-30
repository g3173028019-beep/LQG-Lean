import Lean

/-! Direct coordinate evaluation of the actual Lichnerowicz response, Ricci
trace removal, varying K, and conformal Codazzi connection at Kasner rates
(-2,3,6)/7. The formulas are represented with the *same* common denominator
3·686·(s+1), so all polynomial equalities are field-independent. -/
namespace LQG.Geometry.HLLActualVacuumWeylConstraintResponse

/-- Clear 98(s+1) in δK_i = P_i − 6u(λ_i−1/3).
Here λ_i=l_i/7, u=d/[28(s+1)], d is the numerator of λ_b−λ_c. -/
def kin (s d l p : Int) := 98*(s+1)*p - d*(3*l-7)

/-- Clear 686(s+1) in (1−2λ_i)δK_i. -/
def grav (s d l p : Int) := (7-2*l)*kin s d l p

/-- Full δE_i after exact trace subtraction and inclusion of δRic^TF.
The last term is 2su(axis_i−1/3) with the common denominator cleared. -/
def eAll (s d px py pz nx ny nz : Int) : Int × Int × Int :=
  let X := grav s d (-2) px
  let Y := grav s d 3 py
  let Z := grav s d 6 pz
  let tr := X+Y+Z
  (3*X-tr+49*s*d*(3*nx-1), 3*Y-tr+49*s*d*(3*ny-1), 3*Z-tr+49*s*d*(3*nz-1))

theorem firstTrueElectric (s : Int) : eAll s (-3) 0 1 (-1) 1 0 0 =
    (-9*(98*s+143),-3*(49*s-104),3*(343*s+325)) := by
  unfold eAll grav kin; grind

theorem secondTrueElectric (s : Int) : eAll s 8 (-1) 0 1 0 1 0 =
    (-6*(343*s-33),48*(49*s-1),-6*(49*s+25)) := by
  unfold eAll grav kin; grind

theorem thirdTrueElectric (s : Int) : eAll s (-5) 1 (-1) 0 0 0 1 =
    (3*(833*s+363),-3*(343*s+88),-15*(98*s+55)) := by
  unfold eAll grav kin; grind

/-- Codazzi adds +2u(λ_b−λ_c) to L_b−L_c before division by two;
removing that term would give the wrong magnetic coefficients. -/
def curlNum (s lb lc : Int) :=
  let d := lb-lc
  kin s d lb 1-kin s d lc (-1)+d^2

theorem covariantMagneticNormalization (s lb lc : Int) :
    curlNum s lb lc = 2*(98*(s+1)-(lb-lc)^2) := by unfold curlNum kin; grind

theorem threeTrueMagnetic (s : Int) :
    (curlNum s 3 6, curlNum s 6 (-2), curlNum s (-2) 3) =
    (2*(98*s+89),4*(49*s+17),2*(98*s+73)) := by
  simp only [covariantMagneticNormalization]; grind

/-- Actual Jacobian-column minor from the two Ricci/K calculators, retaining
all inverse-constraint denominators. -/
theorem physicalVacuumMinor (s : Int) :
    let a := eAll s (-3) 0 1 (-1) 1 0 0
    let b := eAll (9*s) 8 (-1) 0 1 0 1 0
    98*(a.1*b.2.1-a.2.1*b.1) = -495*s*9*686^2*(s+1) := by
  simp only [firstTrueElectric, secondTrueElectric]; grind

end LQG.Geometry.HLLActualVacuumWeylConstraintResponse
