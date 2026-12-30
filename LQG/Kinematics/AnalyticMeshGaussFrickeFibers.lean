import LQG.Kinematics.AnalyticMeshGaussOrbitTypes
import LQG.Kinematics.WilsonFrickeCharacterBody
import LQG.Kinematics.UnresolvedWilsonPolarNormalForm
/-! Fricke defects for one fixed actual loop and a Haar auxiliary cycle.
Align only the fixed loop; the free cycle ranges over the *whole*
group. No measurable simultaneous choice of eigenvectors is needed.
The remaining invariant is precisely the Hopf radial variable, also
at the endpoint where the fixed loop is central. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Spin.Central
open ClosedCarrier ClosedCarrier.Laws Tetra
universe u
variable {R:Type u}[Lean.Grind.CommRing R][Euclidean R]
def D (k h:Spin R):R:=Fricke.coordD k.val h.val
theorem D_swap (k h:Spin R):D k h=D h k:=by
 dsimp only [D,Fricke.coordD,Fricke.defect];rw [Q.tr_cyclic];grind
theorem true_trace (k h:Spin R):((k*h*k⁻¹*h⁻¹:Spin R).val).tr=2-D k h:=
 Fricke.actual_commutator k.val h.val k.property h.property
theorem D_conj (g k h:Spin R):D (g*k*g⁻¹) (g*h*g⁻¹)=D k h:=by
 change Fricke.defect (g.val.move k.val).tr (g.val.move h.val).tr ((g.val.move k.val).prod (g.val.move h.val)).tr=_
 rw [Q.move_product _ _ _ g.property];unfold Q.move;rw [Q.tr_conjugate _ _ g.property,Q.tr_conjugate _ _ g.property,Q.tr_conjugate _ _ g.property];rfl
theorem axisRadius (k h:Spin R)(a:R)(on:k.val.v=axis a):
 D k h=axialDiscriminant k.val.tr*(1-polar h):=by
 change Fricke.coordD k.val h.val=_
 rw [Fricke.true_defect _ _ k.property h.property,axial_measured,on]
 have unit:=h.property
 dsimp [Fricke.normCross,axis,V.dot,V.cross,polar,Q.norm] at *;grind
theorem hopf_factor (k:Spin R):
 ∃g:Spin R,∀h:Spin R,D k h=axialDiscriminant k.val.tr*(1-polar (g*h*g⁻¹)):=by
 obtain ⟨r,g,_,rot⟩:=axis_alignment k.val.v
 refine ⟨g,fun h=>?_⟩
 have on:(g*k*g⁻¹:Spin R).val.v=axis r:=(Q.move_vector ..).trans rot
 have tr:(g*k*g⁻¹:Spin R).val.tr=k.val.tr:=Q.tr_conjugate g.val k.val g.property
 rw [←D_conj g k h,axisRadius _ _ r on,tr]
#print axioms true_trace
#print axioms hopf_factor
end LQG.Kinematics.PetalOrientation.Spin.Central
