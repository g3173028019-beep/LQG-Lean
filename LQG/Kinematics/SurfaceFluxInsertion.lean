import LQG.Kinematics.UnitarySurfaceFlux
import LQG.Kinematics.SpinCartesianFlux
/-! Infinitesimal action of the actual exponentiated polygonal flux on an
arbitrary spin matrix element. The generator appears between the two
subedge transports, with the opposite sign for reversed crossings. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Surface
open Spin SpinDiff SpinAxis
set_option backward.isDefEq.respectTransparency false

def observe (m:ℕ) (n:Plane) (d:Point→Direction) (a:Segment→SU2) (x y:Point) (t:ℝ) :=
  D m (rotate n (fun p=>curve (d p) t) a (x,y))
def insertion (m:ℕ) (n:Plane) (d:Point→Direction) (a:Segment→SU2) (x y:Point) :=
  D m (a (x,hit n x y)) * small m (generator (d (hit n x y))) * D m (a (hit n x y,y))

theorem inserted_tangent (m:ℕ) (d:Direction) (l r:SU2) (i j:I m) :
    HasDerivAt (fun t=>D m (l*curve d t*r) i j)
      ((D m l*small m (generator d)*D m r) i j) 0 := by
  simp only [Dmul]
  exact tan_rmul (tan_lmul (axis_spin_tangent m d) (D m l)) (D m r) i j

theorem upward_derivative (m:ℕ) {n:Plane} {x y:Point} (hx:n x≤0) (hy:0<n y)
    (d:Point→Direction) (a:Segment→SU2) (i j:I m) :
    HasDerivAt (fun t=>observe m n d a x y t i j) (insertion m n d a x y i j) 0 := by
  simp only [observe,positive_crossing hx hy]
  exact inserted_tangent _ _ _ _ _ _

theorem downward_derivative (m:ℕ) {n:Plane} {x y:Point} (hx:0<n x) (hy:n y≤0)
    (d:Point→Direction) (a:Segment→SU2) (i j:I m) :
    HasDerivAt (fun t=>observe m n d a x y t i j) (-insertion m n d a x y i j) 0 := by
  simp only [observe,negative_crossing hx hy,←curve_neg]
  have z := (inserted_tangent m (d (hit n x y)) (a (x,hit n x y)) (a (hit n x y,y)) i j)
  simpa only [Function.comp_def,Pi.neg_apply,id_eq,insertion,neg_one_smul,one_smul] using z.scomp_of_eq 0 (hasDerivAt_id (0:ℝ)).neg (by simp)

theorem tangent_off_surface (m:ℕ) {n:Plane} {x y:Point} (s:(0<n x↔0<n y))
    (d:Point→Direction) (a:Segment→SU2) (i j:I m) :
    HasDerivAt (fun t=>observe m n d a x y t i j) 0 0 := by
  simp only [observe,same_side s]
  exact hasDerivAt_const _ _

#print axioms upward_derivative
#print axioms downward_derivative
end LQG.Kinematics.Graph.PL.Surface
