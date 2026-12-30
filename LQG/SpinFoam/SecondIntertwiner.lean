import LQG.SpinFoam.SecondEdgeMagnetic

/-! The ε map really intertwines the fundamental SU₂ action: rotating the
incoming boundary spinor at the second edge is the same right-translation
of its SL₂ frame as for its other three (outgoing) half-links. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

theorem fundamental_columns (h:SU2) : h.val 0 1= -conj (h.val 1 0) ∧ h.val 1 1=conj (h.val 0 0) := by
  have HH : h.valᴴ*h.val=1 := Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup h.property)
  have hc:=congrArg (fun M:Mat2 => M 0 0) HH
  have ho:=congrArg (fun M:Mat2 => M 0 1) HH
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two] at hc ho
  have hd:=(Matrix.mem_specialUnitaryGroup_iff.mp h.property).2
  rw [Matrix.det_fin_two] at hd
  constructor
  · linear_combination -(conj (h.val 1 0))*hd + (h.val 0 0)*ho - (h.val 0 1)*hc
  · linear_combination (conj (h.val 0 0))*hd + (h.val 1 0)*ho - (h.val 1 1)*hc

theorem antipode_rotates (h:SU2) (z:Spinor) : antipode (act h.val z)=act h.val (antipode z) := by
  obtain ⟨hf,hg⟩:=fundamental_columns h
  apply Prod.ext <;> simp [act,antipode,hf,hg] <;>ring

theorem rotate_sink (γ:ℝ) (n:ℕ) (X Y:Frame) (h u:SU2) (ξ:Spinor) (v:ℂ) :
    chartDensity γ n X Y ξ (ray (h*u)) v=chartDensity γ n X (Y*embed h) ξ (ray u) v := by
  have hr (w:Spinor) : herm (antipode (ray (h*u))) w=herm (antipode (ray u)) (transport (embed h) w) := by
    rw [ray_mul,antipode_rotates,herm_adjoint_transport];rfl
  simp only [chartDensity,eprlIntegrand,coherentKernel,angular,transport_mul_frame,compact_preserves_transport,hr]

def secondTranslation (h:SU2) : Fin 4→Frame := fun i=>if i=1 then embed h else 1

theorem second_frame (h:SU2) (G:Fin 4→Frame) (a:Tet) :
    fixLast (G*secondTranslation h) a=if a=1 then fixLast G a*embed h else fixLast G a := by
  induction a using Fin.lastCases with
  | last => rw [gaugeFixed,gaugeFixed,if_neg (by decide)]
  | cast i =>
    by_cases hi:i=1
    · subst i;change G 1 * secondTranslation h 1= _;rw [if_pos (by decide)];rfl
    · have hi': i.castSucc≠(1:Fin 5) := fun hh=>hi (Fin.ext (congrArg (fun x:Fin 5=>x.val) hh))
      simp [fixLast,secondTranslation,hi,hi']

theorem second_density_rotation (γ:ℝ) (D:Boundary) (v:Directions) (h:SU2) (G:Fin 4→Frame) (e:Face) (z:ℂ) :
    weightedFace γ (secondJoint D (fun i=>h*v i)) G e z =
      weightedFace γ (secondJoint D v) (G*secondTranslation h) e z := by
  unfold weightedFace secondJoint
  simp only [second_frame]
  by_cases hs:e.val.1=1
  · have ht:e.val.2≠1:=fun ht=>(ne_of_lt e.property) (hs.trans ht.symm)
    simp only [hs,ht,if_true,if_false];rw [rotate_source]
  · by_cases ht:e.val.2=1
    · simp only [hs,ht,if_true,if_false];rw [rotate_sink]
    · simp [hs,ht]

theorem second_rotation (γ:ℝ) (D:Boundary) (c:ℕ) (h:SU2) (v:Directions) :
    finiteVertex γ (secondJoint D (fun i=>h*v i)) c=finiteVertex γ (secondJoint D v) c := by
  letI : Measure.IsMulRightInvariant (Measure.haar:Measure Frame):=LightlikePort.SL2C.haar_isMulRightInvariant
  letI : Measure.IsMulRightInvariant gaugeHaar:=by unfold gaugeHaar;infer_instance
  unfold finiteVertex vertexAmplitude
  have H (G:Fin 4→Frame) (e:Face) : propagator γ (secondJoint D (fun i=>h*v i)) G e =
      propagator γ (secondJoint D v) (G*secondTranslation h) e :=
    integral_congr_ae (Filter.Eventually.of_forall (second_density_rotation γ D v h G e))
  simp_rw [H]
  rw [integral_mul_right_eq_self (fun G:Fin 4→Frame=>∏ e,propagator γ (secondJoint D v) G e) (secondTranslation h)]

theorem second_magnetic (γ:ℝ) (D:Boundary) (c:ℕ) : hasMagnetic (secondSpins D) (fun v=>finiteVertex γ (secondJoint D v) c) := by
  let s:=secondSpins D
  have innerM (G:Fin 4→Frame) : hasMagnetic s (fun v=>∏ e,propagator γ (secondJoint D v) G e) := by
    have h:=magnetic_integral (μ:=volume) s (fun (z:Face→ℂ) v=>∏ e,weightedFace γ (secondJoint D v) G e (z e))
      (raw_second γ D G) (fun v=>fixedFrameJoint_integrable γ (secondJoint D v) G)
    simpa only [integrate_ten_spinors] using h
  have h:=magnetic_integral (μ:=gaugeHaar) s (fun (G:Fin 4→Frame) v=>∏ e,propagator γ (secondJoint D v) G e)
    innerM (fun v=>vertex_absolutely_convergent γ (secondJoint D v))
  obtain ⟨a,ha⟩:=h
  refine ⟨fun p=>(-1:ℂ)^c*a p,fun v=>?_⟩
  unfold finiteVertex vertexAmplitude
  have hv : (∫ G:Fin 4→Frame,∏ e,propagator γ (secondJoint D v) G e ∂gaugeHaar)=∑ p,a p*coherentBasis s v p := ha v
  change (-1:ℂ)^c*(∫ G:Fin 4→Frame,∏ e,propagator γ (secondJoint D v) G e ∂gaugeHaar)=∑ p,((-1:ℂ)^c*a p)*coherentBasis s v p
  rw [hv,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _;ring

#print axioms second_rotation
#print axioms second_magnetic
end
end LQG.SpinFoam.Edge
