import LQG.SpinFoam.GeneralNodeMagnetic
import LQG.SpinFoam.DoubleGaussProjection

/-! Any of the four free Lorentzian frames can absorb a common compact
rotation at its incident tetrahedron. Haar invariance imposes the
true magnetic intertwiner projector on every such set of coefficients.
In particular rank-zero node labels make the **entire** Lorentzian
vertex vanish, with no assumption of a particular coherent direction. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
noncomputable section

def nodeShift (a : Fin 4) (h : SU2) : Fin 4→Frame := fun i=>if i=a then embed h else 1

lemma node_shift_frame (a : Fin 4) (h : SU2) (G : Fin 4→Frame) (j : Tet) :
    fixLast (G*nodeShift a h) j=if j=a.castSucc then fixLast G j*embed h else fixLast G j := by
  induction j using Fin.lastCases with
  | last => simp [fixLast,gaugeFixed]
  | cast i => simp [fixLast,nodeShift]

lemma node_density_rotation (a : Fin 4) (γ : ℝ) (D : Boundary) (v : Directions)
    (h : SU2) (G : Fin 4→Frame) (e : Face) (z : ℂ) :
    weightedFace γ (nodeJoint a.castSucc D (fun i=>h*v i)) G e z =
      weightedFace γ (nodeJoint a.castSucc D v) (G*nodeShift a h) e z := by
  unfold weightedFace nodeJoint
  simp only [node_shift_frame]
  by_cases hs:e.val.1=a.castSucc
  · have ht:e.val.2≠a.castSucc := fun ht=>(ne_of_lt e.property) (hs.trans ht.symm)
    simp only [hs,ht,if_true,if_false]
    rw [rotate_source]
  · by_cases ht:e.val.2=a.castSucc
    · simp only [hs,ht,if_true,if_false];rw [rotate_sink]
    · simp [hs,ht]

theorem all_node_rotation (a : Fin 4) (γ : ℝ) (D : Boundary) (c : ℕ) (h : SU2) (v : Directions) :
    finiteVertex γ (nodeJoint a.castSucc D (fun i=>h*v i)) c=
      finiteVertex γ (nodeJoint a.castSucc D v) c := by
  letI : Measure.IsMulRightInvariant (Measure.haar:Measure Frame):=LightlikePort.SL2C.haar_isMulRightInvariant
  letI : Measure.IsMulRightInvariant gaugeHaar := by unfold gaugeHaar;infer_instance
  unfold finiteVertex vertexAmplitude
  have H (G:Fin 4→Frame) (e:Face):
      propagator γ (nodeJoint a.castSucc D (fun i=>h*v i)) G e =
        propagator γ (nodeJoint a.castSucc D v) (G*nodeShift a h) e :=
    integral_congr_ae (Filter.Eventually.of_forall (node_density_rotation a γ D v h G e))
  simp_rw [H]
  rw [integral_mul_right_eq_self (fun G:Fin 4→Frame=>∏e,propagator γ (nodeJoint a.castSucc D v) G e) (nodeShift a h)]

def initialDirections (a : Tet) (D : Boundary) : Directions := fun i =>
  let e := faceAt a i
  if e.val.1=a then lift (D.source e) (D.source_norm e)
  else lift (D.sink e) (D.sink_norm e)

lemma read_initial_source (a : Tet) (D : Boundary) (e : Face) :
    (nodeJoint a D (initialDirections a D)).source e=D.source e := by
  by_cases hs : e.val.1=a
  · simp only [nodeJoint,hs,if_true,initialDirections,node_face_table a e (Or.inl hs),ray_lift]
  · simp [nodeJoint,hs]

lemma read_initial_sink (a : Tet) (D : Boundary) (e : Face) :
    (nodeJoint a D (initialDirections a D)).sink e=D.sink e := by
  by_cases ht : e.val.2=a
  · have hs : e.val.1≠a := fun hs=>(ne_of_lt e.2) (hs.trans ht.symm)
    simp only [nodeJoint,ht,if_true,initialDirections,node_face_table a e (Or.inr ht),hs,if_false,ray_lift]
  · simp [nodeJoint,ht]

lemma read_initial_boundary (a : Tet) (D : Boundary) :
    nodeJoint a D (initialDirections a D)=D := by
  have S := funext (read_initial_source a D)
  have T := funext (read_initial_sink a D)
  cases D
  dsimp only [nodeJoint] at S T ⊢
  congr 1 <;> assumption

theorem zero_bad_node (a : Fin 4) (γ : ℝ) (D : Boundary) (c : ℕ)
    (bad : ¬fourAdmissible (nodeSpins a.castSucc D 0) (nodeSpins a.castSucc D 1)
      (nodeSpins a.castSucc D 2) (nodeSpins a.castSucc D 3)) :
    finiteVertex γ D c=0 := by
  have E := zero_of_bad_edges (nodeSpins a.castSucc D)
    (fun v=>finiteVertex γ (nodeJoint a.castSucc D v) c)
    (general_node_magnetic a.castSucc γ D c) (all_node_rotation a γ D c) bad
    (initialDirections a.castSucc D)
  simpa only [read_initial_boundary] using E

#print axioms all_node_rotation
#print axioms zero_bad_node
end
end LQG.SpinFoam.Edge
