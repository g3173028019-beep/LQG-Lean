import LQG.SpinFoam.SecondIntertwiner
import LQG.SpinFoam.BubbleLabels

/-! Magnetic expansion at ANY of the five tetrahedra of the original
Lorentzian vertex. Every face meeting the chosen node has either
source or epsilon-twisted sink polynomial, and the correct four
incident spins. This is needed for the simultaneous four-node melon
rank support, not just one- and two-tetrahedron gluings. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def incident (a : Tet) (e : Face) : Prop := e.val.1=a ∨ e.val.2=a
instance (a : Tet) (e : Face) : Decidable (incident a e) := inferInstanceAs (Decidable (_ ∨ _))

def nodeSlot (a : Tet) (e : Face) : Fin 4 :=
  if faceAt a 0=e then 0 else if faceAt a 1=e then 1 else if faceAt a 2=e then 2 else 3

lemma node_face_table : ∀ a : Tet,∀ e : Face,incident a e→faceAt a (nodeSlot a e)=e := by decide
lemma node_slot_table : ∀ a : Tet,∀ k : Fin 4, incident a (faceAt a k) ∧ nodeSlot a (faceAt a k)=k := by decide

def nodeJoint (a : Tet) (D : Boundary) (v : Directions) : Boundary where
  twoSpin := D.twoSpin
  source := fun e => if e.val.1=a then ray (v (nodeSlot a e)) else D.source e
  sink := fun e => if e.val.2=a then ray (v (nodeSlot a e)) else D.sink e
  source_norm := by intro e;split;exact ray_unit _;exact D.source_norm e
  sink_norm := by intro e;split;exact ray_unit _;exact D.sink_norm e

def nodeSpins (a : Tet) (D : Boundary) : Spins := labelsAt D.twoSpin a

lemma node_incidence_prod (a : Tet) (v : Fin 4→ℂ) :
    (∏ e : Face,if incident a e then v (nodeSlot a e) else 1)=∏ i,v i := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,mul_one]
  have E : univ.filter (incident a)=univ.image (faceAt a) := by
    ext e
    simp only [mem_filter,mem_univ,true_and,mem_image,exists_prop]
    exact ⟨fun h=>⟨_,node_face_table a _ h⟩,by rintro ⟨i,rfl⟩;exact (node_slot_table a i).1⟩
  rw [E,Finset.prod_image]
  · simp_rw [(node_slot_table a _).2]
  · intro i _ j _ h
    simpa only [(node_slot_table a _).2] using congrArg (nodeSlot a) h

theorem raw_general_node (a : Tet) (γ : ℝ) (D : Boundary) (G : Fin 4→Frame) (z : Face→ℂ) :
    hasMagnetic (nodeSpins a D) (fun v=>∏e,weightedFace γ (nodeJoint a D v) G e (z e)) := by
  classical
  let x (e : Face) := if e.val.1=a
    then transport (fixLast G e.val.1) (chart (z e))
    else reverseRay (transport (fixLast G e.val.2) (chart (z e)))
  have hx (e : Face) : x e≠(0,0) := by
    unfold x;split
    · exact transport_ne_zero _ (chart_ne _)
    · exact reverse_nonzero (transport_ne_zero _ (chart_ne _))
  let C (e : Face) := if e.val.1=a then faceRest γ D G e (z e)
    else if e.val.2=a then sinkRest γ D G e (z e) else weightedFace γ D G e (z e)
  let A (i : Fin 4) (p : Fin (nodeSpins a D i+1)) := sourceMag _ (x (faceAt a i)) (hx _) p
  refine ⟨fun p=>(∏ e,C e)*∏i,A i (p i),?_⟩
  intro v
  let T (i : Fin 4) := ∑ p,A i p*LQG.Kinematics.Graph.Spin.D (nodeSpins a D i) (v i) p 0
  have he (e : Face) (h : incident a e) :
      T (nodeSlot a e)=herm (x e) (ray (v (nodeSlot a e)))^(D.twoSpin e) := by
    let i:=nodeSlot a e
    have hi : faceAt a i=e := node_face_table a _ h
    change (∑ p,sourceMag (D.twoSpin (faceAt a i)) (x (faceAt a i)) (hx _) p*
      LQG.Kinematics.Graph.Spin.D (D.twoSpin (faceAt a i)) (v i) p 0)=_
    rw [←source_expansion,hi]
  have each (e : Face) : weightedFace γ (nodeJoint a D v) G e (z e)=
      C e*(if incident a e then T (nodeSlot a e) else 1) := by
    by_cases hs:e.val.1=a
    · have ht:e.val.2≠a := fun ht=>(ne_of_lt e.property) (hs.trans ht.symm)
      rw [if_pos (Or.inl hs : incident a e),he e (Or.inl hs),factor_face]
      simp [C,x,hs,ht,nodeJoint,faceRest]
    · by_cases ht:e.val.2=a
      · rw [if_pos (Or.inr ht : incident a e),he e (Or.inr ht),factor_sink]
        simp [C,x,hs,ht,nodeJoint,sinkRest]
      · have hh:¬incident a e:=not_or.mpr ⟨hs,ht⟩
        simp [C,hh,hs,ht,weightedFace,nodeJoint]
  simp_rw [each]
  rw [Finset.prod_mul_distrib,node_incidence_prod]
  change (∏e,C e)*(∏i,∑p,A i p*LQG.Kinematics.Graph.Spin.D (nodeSpins a D i) (v i) p 0)=_
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Finset.prod_mul_distrib]
  unfold coherentBasis
  ring

theorem general_node_magnetic (a : Tet) (γ : ℝ) (D : Boundary) (c : ℕ) :
    hasMagnetic (nodeSpins a D) (fun v=>finiteVertex γ (nodeJoint a D v) c) := by
  let s := nodeSpins a D
  have innerM (G : Fin 4→Frame) :
      hasMagnetic s (fun v=>∏e,propagator γ (nodeJoint a D v) G e) := by
    have h := magnetic_integral (μ:=volume) s
      (fun (z:Face→ℂ) v=>∏e,weightedFace γ (nodeJoint a D v) G e (z e))
      (raw_general_node a γ D G) (fun v=>fixedFrameJoint_integrable γ (nodeJoint a D v) G)
    simpa only [integrate_ten_spinors] using h
  have h := magnetic_integral (μ:=gaugeHaar) s
    (fun (G:Fin 4→Frame) v=>∏e,propagator γ (nodeJoint a D v) G e) innerM
      (fun v=>vertex_absolutely_convergent γ (nodeJoint a D v))
  obtain ⟨A,hA⟩ := h
  refine ⟨fun p=>(-1:ℂ)^c*A p,fun v=>?_⟩
  unfold finiteVertex vertexAmplitude
  have hv : (∫ G : Fin 4→Frame,∏ e,propagator γ (nodeJoint a D v) G e ∂gaugeHaar)=
      ∑ p,A p*coherentBasis s v p:=hA v
  rw [hv,Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  ring

#print axioms node_incidence_prod
#print axioms raw_general_node
#print axioms general_node_magnetic
end
end LQG.SpinFoam.Edge
