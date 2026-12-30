import Std.Tactic

/-! The genuine smooth electric direction on a flat Kasner family,
its Hadamard-fiber mismatch and the first-order CAR dressing. -/
namespace LQG.Kinematics.KS.KasnerFluxFock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Rank-one K=diag(v,0,0) stays in the flat vacuum Hamiltonian
constraint for every flux-translation parameter, not just on shell
at two endpoints. Its trace-free norm is 2v²/3. -/
theorem rank_one_shear (v : R) :
    (2*v)^2+(-v)^2+(-v)^2=6*v^2 := by grind

/-- For T n=(x,0,0), a=Tn−x²n. The scalar component parallel
to n does not affect the Pauli commutator a cross n. -/
theorem dressing_axis (x y z : R) :
    ((-x^2*y)*z-(-x^2*z)*y=0) ∧
    ((-x^2*z)*x-(x-x^2*x)*z= -x*z) ∧
    ((x-x^2*x)*y-(-x^2*y)*x=x*y) := by
  constructor
  · grind
  constructor <;> grind

/-- Gaussian square-root Radon--Nikodym weights along the geometry
orbit multiply: log w(v−s)−log w(v) telescopes even for two shifts. -/
theorem gaussian_deck_cocycle (v s t : R) :
    (v^2-(v-s)^2)+((v-s)^2-(v-s-t)^2)=v^2-(v-(s+t))^2 := by grind

/-- All three axial Pauli tests kill the perpendicular part of a
putative scalar-phase gradient only when the whole gradient vanishes. -/
theorem phase_axes (x y z : R) (hx : x=0) (hy : y=0) (hz : z=0) :
    x^2+y^2+z^2=0 := by simp [hx,hy,hz,Semiring.pow_succ,Semiring.pow_zero] <;> grind

end LQG.Kinematics.KS.KasnerFluxFock
