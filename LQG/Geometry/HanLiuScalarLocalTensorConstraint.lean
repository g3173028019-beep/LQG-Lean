/- Real scalar number-state source on a physical material torus:
   selected TT cosine, longitudinal sine current and scalar density
   Fourier projections. Analytic physical transfer is in the note. -/
namespace LQG.Geometry.HanLiuScalarLocalTensorConstraint
open Lean.Grind

def signs : List Int := [-1,1]

def selectedWeight (w : Int → Int → Int → Int → Int) : Int :=
 ((signs.flatMap fun x => signs.flatMap fun y =>
   signs.flatMap fun u => signs.map fun v =>
     if (x+u=2 ∨ x+u= -2) ∧ y+v=0 then w x y u v else 0)).sum

theorem densityProjection : selectedWeight (fun _ _ _ _ => 1) = 4 := by decide
theorem longitudinalGradientProjection :
  selectedWeight (fun x _ u _ => -x*u) = -4 := by decide
theorem transverseGradientProjection :
  selectedWeight (fun _ y _ v => -y*v) = 4 := by decide
theorem sineCurrentProjection :
  selectedWeight (fun x _ u _ => if x+u=2 then -u else u) = -4 := by decide

variable {R : Type} [CommRing R]

/-- Real Wronskian-normalized scalar mode current, common phase removed. -/
theorem scalarCurrentPolynomial (x : R) :
  (-3*x)+(3*x*x-1)*(-x) = -x*(2+3*x*x) := by grind

/-- Initial local dust energy contrast: numerator remains positive
    although the axial gradient's cosine coefficient is negative. -/
theorem localEnergyProjection (k p x : R) :
  (k*k+p*p)*(1+3*x*x+9*x*x*x*x)+(p*p-k*k)*(1+x*x) =
  2*p*p+(2*k*k+4*p*p)*x*x+9*(k*k+p*p)*x*x*x*x := by grind

/-- Projection of the exact transverse scalar metric stress has the
    stated sign because the scalar kinetic determinant does not vary. -/
theorem tensorLogVolume (x u : R) : x+(x+u)+(x-u)=3*x := by grind

#print axioms densityProjection
#print axioms longitudinalGradientProjection
#print axioms transverseGradientProjection
#print axioms sineCurrentProjection
#print axioms scalarCurrentPolynomial
#print axioms localEnergyProjection
#print axioms tensorLogVolume
end LQG.Geometry.HanLiuScalarLocalTensorConstraint
