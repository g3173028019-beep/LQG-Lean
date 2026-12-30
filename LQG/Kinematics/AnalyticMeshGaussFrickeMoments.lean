import LQG.Kinematics.AnalyticMeshGaussFrickeFibers
import LQG.Kinematics.TripletWilsonTraceLaw
/-! Genuine SU(2) two-cycle Wilson fluctuation, not a product of trace
means. The two integrations correspond to independent basic matrix Haar
links; Haar is required only on the actual polynomial test algebra. -/
noncomputable section
namespace LQG.Kinematics.PetalOrientation.Spin.Central
open Lean.Grind Tetra MixedOrbit
open LQG.Kinematics.Trefoil.Fiber (Mean)
universe u
variable {R:Type u}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R][Euclidean R]
theorem read_comm (k x:Spin R):probe k k⁻¹ x=2-D k x:=by
 change (x*k*x⁻¹*k⁻¹:Spin R).val.tr=_;rw [true_trace,D_swap x k]
theorem conditional_moments (M:Mean R)(k:Spin R):
 2*M.I (D k)=axialDiscriminant k.val.tr ∧
 3*M.I (fun x=>D k x*D k x)=axialDiscriminant k.val.tr*axialDiscriminant k.val.tr:=by
 have rs: (k⁻¹:Spin R).val.s=k.val.s:=rfl
 have it:(k⁻¹:Spin R).val.tr=k.val.tr:=rfl
 have half:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have c12:12*(12:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have mid:2*midpoint k k⁻¹=tr2 k:=by dsimp [midpoint,tr2,Q.tr];rw [rs];grind
 have r:M.I (probe k k⁻¹)=midpoint k k⁻¹:=by have q:=M.expectation _ half k k⁻¹;grind
 constructor
 · have form:D k=(fun x=>2+(-1:R)*probe k k⁻¹ x):=by funext x;rw [read_comm];grind
   rw [form,M.plus (Poly.constant 2) ((Poly.constant _).mul (Poly.observe k k⁻¹)),M.norm,M.scale _ (Poly.observe k k⁻¹),r]
   dsimp only [axialDiscriminant,tr2] at *;grind
 · have form:(fun x=>D k x*D k x)=(fun x=>(-2+probe k k⁻¹ x)*(-2+probe k k⁻¹ x)+0):=by
     funext x;rw [read_comm];grind
   rw [form,shifted];unfold variance axialDiscriminant;dsimp only [tr2] at *
   rw [it];grind
theorem measured_moments (M:Mean R):
 2*M.I (fun k=>M.I (D k))=3 ∧ 3*M.I (fun k=>M.I (fun x=>D k x*D k x))=10:=by
 have h2:2*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have h3:3*(3:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
 have c:(fun k=>M.I (D k))=(fun k=>2+(-(2:R)⁻¹)*tr2 k):=by
    funext k;have eq:=(conditional_moments M k).1;dsimp only [axialDiscriminant,tr2] at *;grind
 have sq:(fun k=>M.I (fun x=>D k x*D k x))=(fun k=>(3:R)⁻¹*(16+(-8:R)*tr2 k+tr4 k)):=by
    funext k;have eq:=(conditional_moments M k).2;dsimp only [tr4,tr2,axialDiscriminant] at *;grind
 have P:Poly (tr2 (R:=R)):=poly_trace
 have Q:Poly (tr4 (R:=R)):=P.mul P
 have b:Poly (fun k=>16+(-8:R)*tr2 k):=(Poly.constant _).add ((Poly.constant _).mul P)
 constructor
 · rw [c,M.plus (Poly.constant _) ((Poly.constant _).mul P),M.norm,M.scale _ P,fundamental_square];grind
 · rw [sq,M.scale _ (b.add Q),M.plus b Q,M.plus (Poly.constant _) ((Poly.constant _).mul P),M.norm,M.scale _ P,fundamental_square,fourth];grind
#print axioms measured_moments
end LQG.Kinematics.PetalOrientation.Spin.Central
