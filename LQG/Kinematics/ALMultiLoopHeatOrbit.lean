import LQG.Kinematics.ALTwoLoopFluxHeat
/-! Local readout of a *common* colour frame is a different
operation from separately erasing each loop's frame. True SU(2)
conjugation directions are cross products in imaginary-quaternion
coordinates; their rank controls the optimal small-heat flux price. -/
namespace LQG.Kinematics.MultiLoopHeatOrbit
open Lean.Grind
open LQG.Kinematics.PetalOrientation
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def drop (n u:V R):R:=(n.cross u).dot (n.cross u)
theorem axis_energy (n u:V R):drop n u=(n.dot n)*(u.dot u)-(n.dot u)^2:=by
 unfold drop;rw [V.cross_gram];rw [V.dot_comm u n];grind
/-- In the genuine spanning-pair frame, u=(p,0,0),
v=(q,r,0). The residual-orbit inertia is positive definite
iff both p and r are nonzero; it is independent of either
quaternion's real part except via the unit constraint. -/
theorem two_inertia (n:V R)(p q r:R):
 drop n ⟨p,0,0⟩+drop n ⟨q,r,0⟩=
 r^2*n.x^2-2*r*q*n.x*n.y+(p^2+q^2)*n.y^2+(p^2+q^2+r^2)*n.z^2:=by
 dsimp [drop,V.cross,V.dot];grind
theorem residual_det (p q r:R):
 (r^2*(p^2+q^2)-(-r*q)^2)*(p^2+q^2+r^2)=p^2*r^2*(p^2+q^2+r^2):=by grind
/-- Actual two measured half-traces vanish simultaneously on both
backgrounds, but only the common colour frame sees their
nonzero mixed Wilson. Both fine background orbits are regular. -/
def pure (x y z:R):Q R:=⟨0,⟨x,y,z⟩⟩
theorem mixed_witness :
 (pure (1:R) 0 0).norm=1 ∧ (pure (3/5:R) (4/5) 0).norm=1 ∧
 (pure (0:R) 1 0).norm=1 ∧
 ((pure (1:R) 0 0).prod (pure (3/5) (4/5) 0)).s= -(3/5:R) ∧
 ((pure (1:R) 0 0).prod (pure 0 1 0)).s=0 ∧
 LQG.Kinematics.HandleFluxHeat.del (0:R) 0 (-(3/5))=(16/25:R) ∧
 LQG.Kinematics.HandleFluxHeat.del (0:R) 0 0=1:=by
 dsimp [pure,Q.norm,Q.prod,V.dot,LQG.Kinematics.HandleFluxHeat.del];grind
/-- Witness for an independent tangent even exactly at a central
first holonomy: z still changes there along the noncentral second
axis. A naive count of only one-loop class gradients misses it. -/
theorem one_central (x y:R)(h:x^2=1):
 LQG.Kinematics.HandleFluxHeat.diagX y*LQG.Kinematics.HandleFluxHeat.diagZ (x*y)-
 (LQG.Kinematics.HandleFluxHeat.offXZ y x (x*y))^2=(1-y^2)^2/16:=by
 dsimp [LQG.Kinematics.HandleFluxHeat.diagX,LQG.Kinematics.HandleFluxHeat.diagZ,
 LQG.Kinematics.HandleFluxHeat.offXZ];grind
#print axioms axis_energy
#print axioms residual_det
#print axioms mixed_witness
#print axioms one_central
end LQG.Kinematics.MultiLoopHeatOrbit
