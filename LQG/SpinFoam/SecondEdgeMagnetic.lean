import LQG.SpinFoam.DoubleTetrahedron

/-! The second gluing is not four outgoing source legs: the shared face
(0,1) terminates at vertex 1. Its ε-twisted *sink* is holomorphic in its
boundary spinor and is expanded separately, before the Lorentz Haar integral. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def incidentOne (e:Face) : Prop := e.val.1=1 ∨ e.val.2=1
instance (e:Face) : Decidable (incidentOne e) := inferInstanceAs (Decidable (_ ∨ _))
def secondSlot (e:Face) : Fin 4 := if e.val.2=1 then 0 else sideIndex e

theorem incident_table : ∀ e:Face,incidentOne e → secondLeg (secondSlot e)=e := by decide
theorem leg_table : ∀ i:Fin 4,incidentOne (secondLeg i) ∧ secondSlot (secondLeg i)=i := by decide

theorem second_prod (v:Fin 4→ℂ) :
    (∏ e:Face,if incidentOne e then v (secondSlot e) else 1)=∏ i,v i := by
  classical
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one,mul_one]
  have he : univ.filter incidentOne=univ.image secondLeg := by
    ext e;simp only [mem_filter,mem_univ,true_and,mem_image,exists_prop]
    exact ⟨fun h=>⟨_,incident_table e h⟩,by rintro ⟨i,rfl⟩;exact (leg_table i).1⟩
  rw [he,Finset.prod_image]
  · simp_rw [(leg_table _).2]
  · intro i _ j _ hh;simpa only [(leg_table _).2] using congrArg secondSlot hh

theorem twist_sink (z b:Spinor) : herm (antipode z) b=herm (reverseRay b) z := by
  simp [herm,antipode,reverseRay];ring

theorem reverse_nonzero {z:Spinor} (hz:z≠(0,0)) : reverseRay z≠(0,0) := by
  intro h
  apply hz
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  simpa [reverseRay] using Prod.ext (show z.1=0 by simpa [reverseRay] using h2) (show z.2=0 by simpa [reverseRay] using h1)

def sinkRest (γ : ℝ) (D : Boundary) (G : Fin 4→Frame) (e : Face) (u : ℂ) : ℂ :=
  let n:=D.twoSpin e
  let a:=transport (fixLast G e.val.1) (chart u)
  let b:=transport (fixLast G e.val.2) (chart u)
  (coherentPhase γ*((n:ℂ)+1)) *
    (exp (↑(γ*((n:ℝ)/2)*Real.log (sizeSq b/sizeSq a))*Complex.I) *
      (herm a (D.source e)/(Real.sqrt (sizeSq a*sizeSq b):ℂ))^n)/
        ((sizeSq a*sizeSq b:ℝ):ℂ)

theorem factor_sink (γ : ℝ) (D : Boundary) (G : Fin 4→Frame) (e : Face) (u : ℂ) :
    weightedFace γ D G e u=sinkRest γ D G e u*herm (reverseRay (transport (fixLast G e.val.2) (chart u))) (D.sink e)^(D.twoSpin e) := by
  unfold weightedFace chartDensity eprlIntegrand coherentKernel angular sinkRest
  dsimp only
  simp_rw [div_pow,mul_pow,twist_sink];ring

theorem raw_second (γ:ℝ) (D:Boundary) (G:Fin 4→Frame) (z:Face→ℂ) :
    hasMagnetic (secondSpins D) (fun v=>∏ e,weightedFace γ (secondJoint D v) G e (z e)) := by
  classical
  let a (e:Face):=transport (fixLast G e.val.1) (chart (z e))
  let b (e:Face):=transport (fixLast G e.val.2) (chart (z e))
  let x (e:Face):=if e.val.1=1 then a e else reverseRay (b e)
  have hx (e:Face) : x e≠(0,0) := by
    unfold x;split;exact transport_ne_zero _ (chart_ne _);exact reverse_nonzero (transport_ne_zero _ (chart_ne _))
  let C (e:Face):=if e.val.1=1 then faceRest γ D G e (z e) else if e.val.2=1 then sinkRest γ D G e (z e) else weightedFace γ D G e (z e)
  let A (i:Fin 4) (p:Fin (secondSpins D i+1)):=sourceMag _ (x (secondLeg i)) (hx _) p
  refine ⟨fun p=>(∏ e,C e)*∏ i,A i (p i),?_⟩
  intro v
  let T (i:Fin 4):=∑ p,A i p*LQG.Kinematics.Graph.Spin.D (secondSpins D i) (v i) p 0
  have he (e:Face) (h:incidentOne e) :
      T (secondSlot e)=herm (x e) (ray (v (secondSlot e)))^(D.twoSpin e) := by
    let i:=secondSlot e
    have hi:secondLeg i=e:=incident_table _ h
    change (∑ p,sourceMag (D.twoSpin (secondLeg i)) (x (secondLeg i)) (hx _) p*
      LQG.Kinematics.Graph.Spin.D (D.twoSpin (secondLeg i)) (v i) p 0)=_
    rw [←source_expansion,hi]
  have each (e:Face) : weightedFace γ (secondJoint D v) G e (z e)=C e*(if incidentOne e then T (secondSlot e) else 1) := by
    by_cases hs:e.val.1=1
    · have ht:e.val.2≠1 := fun ht=> (ne_of_lt e.property) (hs.trans ht.symm)
      have hh:incidentOne e:=Or.inl hs
      rw [if_pos hh,he e hh,factor_face]
      simp [C,x,hs,ht,secondSlot,secondJoint,faceRest,a]
    · by_cases ht:e.val.2=1
      · have hh:incidentOne e:=Or.inr ht
        rw [if_pos hh,he e hh,factor_sink]
        simp [C,x,hs,ht,secondSlot,secondJoint,sinkRest,b]
      · have hh:¬incidentOne e:=not_or.mpr ⟨hs,ht⟩
        simp [C,hh,hs,ht,weightedFace,secondJoint]
  simp_rw [each]
  rw [Finset.prod_mul_distrib,second_prod]
  change (∏ e,C e)*(∏ i,∑ p,A i p*LQG.Kinematics.Graph.Spin.D (secondSpins D i) (v i) p 0)=_
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p _;rw [Finset.prod_mul_distrib];unfold coherentBasis;ring

#print axioms raw_second
end
end LQG.SpinFoam.Edge
