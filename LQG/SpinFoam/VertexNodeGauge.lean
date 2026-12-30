import LQG.SpinFoam.PhysicalMagneticVertex
import LQG.SpinFoam.NativeWaveCasimirs

/-! All four rays incident at a shared node can be rotated together without
changing the integrated Lorentzian EPRL vertex. The proof is an actual
right-Haar change on that one free SL(2,C) frame; unitary preservation of
both radial factors is checked before integration. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

abbrev embed (h : SU2) : Frame := LightlikePort.SL2C.ofSU2 h

theorem transport_unitary_inverse (h : SU2) (z : Spinor) : act h.val (transport (embed h) z)=z := by
  have he : transport (embed h) z=act h.valᴴ z := by
    apply Prod.ext <;> simp [act,transport,embed,Matrix.conjTranspose_apply]
  have hi : h.val*h.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup h.property)
  rw [he]
  have hmul (A B : Mat2) (x : Spinor) : act A (act B x)=act (A*B) x := by
    apply Prod.ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [hmul,hi]
  exact Prod.ext (by simp [act]) (by simp [act])

theorem compact_preserves_transport (h : SU2) (z : Spinor) : sizeSq (transport (embed h) z)=sizeSq z := by
  apply Complex.ofReal_injective
  rw [←herm_self_size,←herm_self_size,herm_adjoint_transport]
  change herm (act h.val (transport (embed h) z)) z=_
  rw [transport_unitary_inverse]

theorem ray_mul (h u : SU2) : ray (h*u)=act h.val (ray u) := by
  apply Prod.ext <;> simp [ray,act,Matrix.mul_apply,Fin.sum_univ_two]

theorem rotate_source (γ : ℝ) (n : ℕ) (X Y : Frame) (h u : SU2) (η : Spinor) (v : ℂ) :
    chartDensity γ n X Y (ray (h*u)) η v=chartDensity γ n (X*embed h) Y (ray u) η v := by
  have hr (w : Spinor) : herm w (ray (h*u))=herm (transport (embed h) w) (ray u) := by
    rw [ray_mul,herm_swap (transport _ _) _,herm_adjoint_transport]
    exact herm_swap _ _
  simp only [chartDensity,eprlIntegrand,coherentKernel,angular,transport_mul_frame,compact_preserves_transport,hr]

def nodeTranslation (h : SU2) : Fin 4→Frame := fun i => if i=0 then embed h else 1

theorem shift_frame (h : SU2) (G : Fin 4→Frame) (a : Tet) :
    fixLast (G*nodeTranslation h) a=if a=0 then fixLast G a*embed h else fixLast G a := by
  induction a using Fin.lastCases with
  | last =>
    rw [gaugeFixed,gaugeFixed,if_neg (by decide)]
  | cast i =>
    by_cases h0 : i=0
    · subst i;change G 0 * nodeTranslation h 0 = _;rw [if_pos (by decide)];rfl
    · have h0' : i.castSucc≠0 := fun eq => h0 (Fin.castSucc_inj.mp (by simpa using eq))
      simp [fixLast,nodeTranslation,h0,h0']

theorem shifted_density (γ : ℝ) (D : Boundary) (u : Directions) (h : SU2) (G : Fin 4→Frame) (e : Face) (z : ℂ) :
    weightedFace γ (atJoint D (fun i => h*u i)) G e z =
    weightedFace γ (atJoint D u) (G*nodeTranslation h) e z := by
  unfold weightedFace atJoint
  simp only [shift_frame,if_neg (right_nonzero e)]
  by_cases he : e.val.1=0
  · simp only [he,ite_true]
    rw [rotate_source]
  · simp [he]

theorem joint_rotation (γ : ℝ) (D : Boundary) (c : ℕ) (h : SU2) (u : Directions) :
    jointValue γ D c (fun i => h*u i)=jointValue γ D c u := by
  letI : Measure.IsMulRightInvariant (Measure.haar : Measure Frame) := LightlikePort.SL2C.haar_isMulRightInvariant
  letI : Measure.IsMulRightInvariant gaugeHaar := by unfold gaugeHaar;infer_instance
  unfold jointValue finiteVertex vertexAmplitude
  have H (G : Fin 4→Frame) (e : Face) : propagator γ (atJoint D (fun i => h*u i)) G e=
      propagator γ (atJoint D u) (G*nodeTranslation h) e :=
    integral_congr_ae (Filter.Eventually.of_forall (shifted_density _ _ _ _ _ _))
  simp_rw [H]
  rw [integral_mul_right_eq_self (fun G : Fin 4→Frame => ∏ e,propagator γ (atJoint D u) G e) (nodeTranslation h)]

#print axioms rotate_source
#print axioms joint_rotation
end
end LQG.SpinFoam.Edge
