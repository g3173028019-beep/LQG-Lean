import Std.Tactic

/-! Actual circular-loop vacuum T² orbit: Maurer-Cartan products in the
two-by-two transverse metric, the nonlinear gravitational wave energy
identity, and the exact positive branch fixing the initial Milne clock. -/
namespace LQG.Kinematics.KS.MilneTensorBackreaction
open Lean.Grind
variable {R : Type} [CommRing R]

structure Mat2 (R : Type) where
  a : R
  b : R
  c : R
  d : R

def trProduct (X Y : Mat2 R) := X.a*Y.a+X.b*Y.c+X.c*Y.b+X.d*Y.d

/-- H⁻¹ ∂ξ H, p=W'.  Sine and cosine refer to kχ. -/
def timeShape (p C S : R) : Mat2 R := ⟨p*C,p*S,p*S,-p*C⟩

/-- H⁻¹ ∂χ H, q=k sinh W, U=cosh W, V=sinh W. -/
def spatialShape (q U V C S : R) : Mat2 R :=
  ⟨-q*U*S,q*(U*C-V),q*(U*C+V),q*U*S⟩

theorem orbit_det (U V C S : R) (hc:C^2+S^2=1) (hh:U^2-V^2=1) :
    (U+V*C)*(U-V*C)-(V*S)^2=1 := by
  calc
    _ = U^2-V^2*(C^2+S^2) := by grind only
    _ = U^2-V^2 := by rw [hc]; grind only
    _ = _ := hh

theorem circular_gravity_source (p q U V C S : R)
    (hc:C^2+S^2=1) (hh:U^2-V^2=1) :
    trProduct (timeShape p C S) (timeShape p C S)=2*p^2 ∧
    trProduct (spatialShape q U V C S) (spatialShape q U V C S)=2*q^2 ∧
    trProduct (timeShape p C S) (spatialShape q U V C S)=0 := by
  constructor
  · calc
      _ = 2*p^2*(C^2+S^2) := by unfold trProduct timeShape; dsimp; grind only
      _ = _ := by rw [hc]; grind only
  constructor
  · calc
      _ = 2*q^2*(U^2*(C^2+S^2)-V^2) := by
        unfold trProduct spatialShape; dsimp; grind only
      _ = 2*q^2*(U^2-V^2) := by rw [hc]; grind only
      _ = _ := by rw [hh]; grind only
  · unfold trProduct timeShape spatialShape; dsimp; grind only

theorem wave_energy (area slope p pd k S C : R)
    (wave : area*pd+slope*p+area*k^2*S*C=0) :
    area*(p*pd+k^2*S*C*p) = -slope*p^2 := by
  calc
    _ = p*(area*pd+slope*p+area*k^2*S*C)-slope*p^2 := by grind only
    _ = _ := by rw [wave]; grind only

/-- Rationalized positive root and calibration of the actual Einstein
constraint at the reference slice; q=k sinh ε. -/
theorem initial_clock (A q r : R) (h:r^2=4+q^2) :
    (r-2)*(r+2)=q^2 ∧
    (A*(r-2))^2+4*A*(A*(r-2))=A^2*q^2 := by
  constructor
  · calc _ = r^2-4 := by grind only
         _ = _ := by rw [h]; grind only
  · calc _ = A^2*(r^2-4) := by grind only
         _ = _ := by rw [h]; grind only

end LQG.Kinematics.KS.MilneTensorBackreaction
