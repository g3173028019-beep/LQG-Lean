import LQG.SpinFoam.ParitySpinor
import LQG.SpinFoam.BoostClosure

/-! A constructive involution on critical four-simplex configurations
before eliminating the ten CP¹ spinors, including the complete complex
kernel ratio. Conditional on existence; does not assert exactly two critical
orbits or nondegenerate critical Hessians. -/
namespace LQG.SpinFoam
open Complex Matrix Finset
open scoped ComplexConjugate BigOperators
noncomputable section

theorem parityFrame_involution (X : Frame) : parityFrame (parityFrame X)=X := by
  apply Subtype.ext
  change (parityFrame X).val.adjugate.conjTranspose=X.val
  change (X.val.adjugate.conjTranspose).adjugate.conjTranspose=X.val
  ext i j;fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,Matrix.conjTranspose_apply]

def parityData (D : VertexDatum) : VertexDatum :=
  {D with frame := fun a => parityFrame (D.frame a),
          z := fun e => dualSpinor (D.frame e.val.1) (D.z e),
          nonzero := fun e => dualSpinor_ne _ (D.nonzero e)}

theorem parityData_involution (D : VertexDatum) : parityData (parityData D)=D := by
  have hf : (fun a => parityFrame (parityFrame (D.frame a)))=D.frame := funext (fun _ => parityFrame_involution _)
  have hz : (fun e : Face => dualSpinor (parityFrame (D.frame e.val.1)) (dualSpinor (D.frame e.val.1) (D.z e)))=D.z :=
    funext (fun e => dual_twice _ (D.nonzero e))
  simp [parityData,hf,hz]

def spinorCritical (D : VertexDatum) : Prop :=
  ∀ e w,tangentGap (D.frame e.val.1) (D.frame e.val.2) (D.z e) w=0

theorem paired_spinor_critical (D : VertexDatum) (h : spinorCritical D) : spinorCritical (parityData D) :=
  fun e => dual_stationary _ _ (D.nonzero e) (h e)

theorem paired_log (D : VertexDatum) (h : spinorCritical D) (e : Face) :
    logRatio (parityData D) e = -logRatio D e :=
  dual_log_opposite _ _ (D.nonzero e) (h e)

theorem paired_rate (D : VertexDatum) (h : spinorCritical D) : rate (parityData D)=rate D := by
  unfold rate
  apply Finset.prod_congr rfl
  intro e _
  simp only [parityData,faceRatio,lorentzRatio,←angular_normSq,
    dual_angular_same _ _ (D.nonzero e) (h e)]

structure StationaryData (p : Face→ℝ) (D : VertexDatum) : Prop where
  maximal : rate D=1
  spinor : spinorCritical D
  rotation : ∀ a k,nodeClosure D a k=0
  boost : ∀ a k,weightedClosure p D a k=0

theorem paired_stationary (p : Face→ℝ) (D : VertexDatum) (h : StationaryData p D) :
    StationaryData p (parityData D) :=
  ⟨(paired_rate D h.spinor).trans h.maximal,paired_spinor_critical D h.spinor,h.rotation,h.boost⟩

theorem paired_face_phase (p : Face→ℝ) (D : VertexDatum) (h : spinorCritical D) (e : Face) :
    labelledFace p (parityData D) e =
    exp (↑(-2*(p e*logRatio D e))*I) * labelledFace p D e := by
  unfold labelledFace coherentKernel
  change exp (↑(p e*logRatio (parityData D) e)*I) *
      angular _ _ _ _ ^ (D.twoSpin e) = _*(exp (↑(p e*logRatio D e)*I) * _)
  rw [paired_log D h]
  simp only [parityData,dual_angular_same _ _ (D.nonzero e) (h e)]
  rw [←mul_assoc,←exp_add]
  congr 2
  push_cast
  ring

theorem paired_vertex_phase (p : Face→ℝ) (D : VertexDatum) (h : spinorCritical D) :
    labelledVertex p (parityData D)=
      exp (↑(-2*(∑ e,p e*logRatio D e))*I)*labelledVertex p D := by
  unfold labelledVertex
  simp_rw [paired_face_phase p D h]
  rw [Finset.prod_mul_distrib,←exp_sum]
  congr 2
  rw [Finset.mul_sum,ofReal_sum,Finset.sum_mul]

/-- Projective rephasing, the SL₂ sign at each frame and any common left
Lorentz gauge change which preserve both transported norms up to a common
positive factor cannot reverse a nonzero face logarithm. -/
def normGaugeEquivalent (D E : VertexDatum) : Prop :=
  ∀ f,∃ r : ℝ,0<r ∧
    sizeSq (transport (E.frame f.val.1) (E.z f))=r*sizeSq (transport (D.frame f.val.1) (D.z f)) ∧
    sizeSq (transport (E.frame f.val.2) (E.z f))=r*sizeSq (transport (D.frame f.val.2) (D.z f))

theorem separate_parity_branches {D : VertexDatum} (h : spinorCritical D)
    (hn : ∃ e,logRatio D e≠0) : ¬normGaugeEquivalent D (parityData D) := by
  intro eq
  obtain ⟨e,he⟩ := hn
  obtain ⟨r,hr,hA,hB⟩ := eq e
  have hL : logRatio (parityData D) e=logRatio D e := by
    unfold logRatio; rw [hA,hB,mul_div_mul_left _ _ hr.ne']
  rw [paired_log D h] at hL
  exact he (by linarith)

#print axioms parityData_involution
#print axioms paired_stationary
#print axioms paired_vertex_phase
#print axioms separate_parity_branches
end
end LQG.SpinFoam
