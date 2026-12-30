import Std.Tactic

/-! Gauge-covariant block embeddings of graph fermions: squared
energies at two successive dyadic meshes, exact point-insertion
compression, block spin moments and the spectral obstruction to
exact cylindrical time consistency. -/
namespace LQG.Kinematics.FermionCylindricalTime
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Fine axial sine s, cosine c, coarse angle twice the fine
angle. With both energies in a_common units, the fine energy is
2*s and the coarse one is 2*s*c. -/
theorem period_mismatch (s c : R) (circle:s^2+c^2=1) :
    (2*s)^2-(2*s*c)^2=4*s^4 := by grind

/-- Any linear lift intertwining the coarse and the fine evolutions
would intertwine their squares. On this whole coarse-momentum
fiber the fine square is scalar, so no sign/helicity choice helps. -/
theorem squared_intertwining (ef ec v : R)
    (h:ef^2*v=ec^2*v) : (ef^2-ec^2)*v=0 := by grind

theorem impossible_axial_lift (s c v inv : R) (circle:s^2+c^2=1)
    (unit:inv*(4*s^4)=1) (h:(2*s)^2*v=(2*s*c)^2*v) : v=0 := by
  have z : (4*s^4)*v=0 := by
    rw [← period_mismatch s c circle]
    exact squared_intertwining _ _ _ h
  calc v = (inv*(4*s^4))*v := by rw [unit]; grind
       _ = inv*((4*s^4)*v) := by grind
       _ = 0 := by rw [z]; grind

/-- An exactly point-cylindrical insertion is uniform over the
eight half-period aliases. Their spin-vector coefficients cancel
at every time, leaving cos(E t)I. -/
theorem point_spin_cancel (x : R) :
    x-x+x-x+x-x+x-x=0 := by grind

/-- Fine cube reconstruction with its physical fermion transported
to the marked base vertex. Products of the other two axis weights
sum to one; axial signed weight is cos(z)=2*cos²(z/2)-1. -/
theorem signed_weight (x y z : R) :
    (x-(1-x))*(y+(1-y))*(z+(1-z))=2*x-1 := by grind
theorem total_weight (x y z : R) :
    (x+(1-x))*(y+(1-y))*(z+(1-z))=1 := by grind

/-- Point compression cannot itself be a one-parameter time group:
the sin(E s)*sin(E t) term is missing from its composition. -/
theorem cosine_group_defect (cs ct ss st : R) :
    cs*ct-(cs*ct-ss*st)=ss*st := by grind

/-- Exact positive contraction defect in the axially polarized
block interpolation, equal to sin²(E t) sin²(z). -/
theorem box_axial_defect (c s ct st : R) (tz:ct^2+st^2=1)
    (cz:c^2+s^2=1) :
    1-(ct^2+st^2*c^2)=st^2*s^2 := by grind
end LQG.Kinematics.FermionCylindricalTime
