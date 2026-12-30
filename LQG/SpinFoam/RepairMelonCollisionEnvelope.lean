import LQG.SpinFoam.RepairPhysicalCrossSchur
namespace LQG.SpinFoam.Melon
open Complex Matrix Finset MeasureTheory LightlikePort Edge Magnetic
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open scoped ComplexConjugate Matrix ENNReal
noncomputable section
set_option maxHeartbeats 900000

def collisionConstant : ℝ≥0∞ := ENNReal.ofReal (32*(1+Real.cosh 1))
def relativeFace (G:Groups)(e:Face):Frame := (fixLast G e.val.1)⁻¹*fixLast G e.val.2

lemma physical_prop (γ:ℝ)(D:Boundary)(G:Groups)(e:Face) :
    propagator γ D G e =
      chartPhysical γ (D.twoSpin e) (fixLast G e.val.1) (fixLast G e.val.2) (D.source e) (D.sink e) := by
  unfold propagator weightedFace chartPhysical
  rw [integral_const_mul]

lemma spherical_le_collision (g:Frame) : sphericalENN g ≤ collisionENN g := by
  unfold collisionENN
  split_ifs with h
  · exact le_top
  · unfold sphericalENN sphericalCollision
    apply ENNReal.ofReal_le_ofReal
    have hr:0≤Real.arcosh (coshDist g):=Real.arcosh_nonneg (coshDist_at_least_one g)
    have hJ:1≤collisionFactor (Real.arcosh (coshDist g)):=by
      unfold collisionFactor
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    exact le_mul_of_one_le_right (sphericalBound_pos g).le hJ

lemma physical_bound_angular (γ:ℝ)(n:ℕ)(X Y U V:Frame) :
    ENNReal.ofReal ‖((n:ℂ)+1)^2*(∫z:rotations,
      conj (chartPhysical γ n X Y (ray z.1) (ray z.2)) *
      chartPhysical γ n U V (ray z.1) (ray z.2) ∂rotationMeasure)‖ ≤
        (collisionConstant * collisionENN (X⁻¹*Y))*
          (collisionConstant * collisionENN (U⁻¹*V)) := by
  obtain ⟨u,v,r,h⟩:=exists_cartan (X⁻¹*Y)
  obtain ⟨a,b,s,h'⟩:=exists_cartan (U⁻¹*V)
  have h1:X⁻¹*Y=embed u*cartanFrame (2*(r/2))*embed v:=by
    rw [show 2*(r/2)=r by ring,←cartan_bridge];exact h
  have h2:U⁻¹*V=embed a*cartanFrame (2*(s/2))*embed b:=by
    rw [show 2*(s/2)=s by ring,←cartan_bridge];exact h'
  rw [physical_cross γ n X Y U V u v a b (r/2) (s/2) h1 h2,
    Fintype.sum_prod_type]
  let A:=rotatedCarrier γ (r/2) n u v
  let B:=rotatedCarrier γ (s/2) n a b
  change ENNReal.ofReal ‖∑i,∑j,B j i*conj (A j i)‖≤_
  calc
    _ ≤ ENNReal.ofReal (hsNorm A*hsNorm B):=ENNReal.ofReal_le_ofReal (hs_trace_cross A B)
    _ = ENNReal.ofReal (hsNorm A)*ENNReal.ofReal (hsNorm B):=
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul' (rotated_carrier_envelope γ n X Y u v (r/2) h1)
      (rotated_carrier_envelope γ n U V a b (s/2) h2)

def collisionVertex (G:Groups) : ℝ≥0∞ := ∏e:Face,collisionENN (relativeFace G e)

lemma collisionVertex_meas : Measurable collisionVertex := by
  unfold collisionVertex relativeFace
  exact Finset.measurable_prod _ (fun e _=>collisionENN_meas.comp
    ((fix_meas e.val.1).inv.mul (fix_meas e.val.2)))

lemma collisionVertex_finite : (∫⁻G,collisionVertex G ∂gaugeHaar)<⊤ := by
  haveI : gaugeHaar.IsHaarMeasure := by unfold gaugeHaar;infer_instance
  rw [Measure.isMulLeftInvariant_eq_smul gaugeHaar haar4,lintegral_smul_measure]
  apply ENNReal.mul_lt_top (by simp)
  have H : ∀G:Groups, collisionVertex G =
      linkProd (fun a b=>collisionENN ((gauge G a)⁻¹*gauge G b)) := by
    intro G
    unfold collisionVertex relativeFace
    simp only [fixLast_eq_gauge]
    let e : Face ≃ Σ a : Tet, {b:Tet//a<b}:=
      ⟨fun q=>⟨q.val.1,⟨q.val.2,q.property⟩⟩,fun q=>⟨(q.1,q.2.val),q.2.property⟩,
      fun _=>rfl,fun _=>rfl⟩
    calc
      _ = ∏q:Σ a:Tet,{b:Tet//a<b}, collisionENN ((gauge G q.1)⁻¹*gauge G q.2.val) :=
        Fintype.prod_equiv e _ _ (fun _=>rfl)
      _ = _ := by
        rw [Fintype.prod_sigma]
        unfold linkProd
        apply prod_congr rfl
        intro i hi
        exact (prod_subtype (Finset.Ioi i) (by simp) (fun j=>collisionENN
          ((gauge G i)⁻¹*gauge G j))).symm
  simp_rw [H]
  exact full_collisionENN_finite

#print axioms physical_bound_angular
#print axioms collisionVertex_finite
end
end LQG.SpinFoam.Melon
