import LQG.SpinFoam.RepairScreenedCrossSchur
import LQG.SpinFoam.RepairScreenedActualProjection

/-! Actual extension of compact Schur diagonality to every plane
Hilbert vector, using the true complete selected-charge Haar basis.
The orthogonal remainder of the original minimal projector has
zero screened pairing with its actual minimal sector. -/
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset LightlikePort
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open LQG.SpinFoam.Edge
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 250000

lemma screen_translation_one(n:ℕ)(γ:ℝ)(i:MagIx n):
    translatedMagnetic n γ 1 i=minimalMagnetic n (γ*((n:ℝ)/2)) i:=by
  exact screenU_one n γ _

theorem screenCross_minimal_orthogonal(n:ℕ)(γ a:ℝ)(ha:1<a)
    (i:MagIx n)(w:L2C)(hw:∀j:MagIx n,⟪minimalMagnetic n (γ*((n:ℝ)/2)) j,w⟫_ℂ=0):
    screenCross n γ a (minimalMagnetic n (γ*((n:ℝ)/2)) i) w=0:=by
  let p:=γ*((n:ℝ)/2)
  let x:=planeToCompact n p w
  let f (r:Label):L2C:=if h:charge r=(n:ℤ) then
      (pwBasis.repr x r) • selectedChart n p ⟨r,h⟩ else 0
  have hf(r:Label):planeToCompact n p (f r)=(pwBasis.repr x r) • pwBasis r:=by
    unfold f
    by_cases hc:charge r=(n:ℤ)
    · rw [dif_pos hc,map_smul,actual_selected_transport,pwBasis_apply]
    · rw [dif_neg hc,map_zero,pwBasis.repr_apply_apply,pwBasis_apply,
        wrong_charge_coeff n r x (actual_plane_charge n p w) hc,zero_smul]
  have hsum:Tendsto (fun A:Finset Label=>∑r∈A,f r) atTop (𝓝 w):=by
    apply (planeToCompact n p).isometry.isEmbedding.tendsto_nhds_iff.2
    refine Filter.Tendsto.congr ?_ (pwBasis.hasSum_repr x)
    intro A
    change (∑r∈A,pwBasis.repr x r • pwBasis r)=planeToCompact n p (∑r∈A,f r)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun r _=>(hf r).symm)
  let L:=screenCrossRight n γ a ha (minimalMagnetic n p i)
  have hz(r:Label):L (f r)=0:=by
    unfold f
    by_cases hc:charge r=(n:ℤ)
    · rw [dif_pos hc,map_smul]
      have hr:∃ k:ℕ,∃ j:I (n+2*k),r=typeColumn n k j:=by
        have ht:=actual_type_index n (⟨r,hc⟩:Selected (n:ℤ))
        obtain ⟨j,hj⟩:=fixed_type_column_complete n r.tgt.val r ht hc
        exact ⟨r.tgt.val,j,hj⟩
      obtain ⟨k,j,hj⟩:=hr
      have e:selectedChart n p (⟨r,hc⟩:Selected (n:ℤ))=higherState n k p j:=by
        unfold higherState
        congr 1
        exact Subtype.ext hj
      by_cases hk:k=0
      · subst k
        have hcoef:pwBasis.repr x r=0:=by
          rw [pwBasis.repr_apply_apply,pwBasis_apply,
            ←actual_selected_transport n p (⟨r,hc⟩:Selected (n:ℤ))]
          unfold x
          rw [(planeToCompact n p).inner_map_map,e,actual_higherState_base]
          exact hw j
        rw [hcoef,zero_smul]
      · have hl:L (higherState n k p j)=0:=by
          change screenCross n γ a (minimalMagnetic n p i) (higherState n k p j)=0
          rw [←actual_higherState_base n p i]
          exact screenCross_higher_distinct n 0 k γ a ha (Ne.symm hk) i j
        rw [e,hl,smul_zero]
    · rw [dif_neg hc,map_zero]
  have hzero(A:Finset Label):L (∑r∈A,f r)=0:=by
    rw [map_sum]
    simp_rw [hz,sum_const_zero]
  have ht: Tendsto (fun A:Finset Label=>L (∑r∈A,f r)) atTop (𝓝 (L w)):=
    (L.continuous.tendsto w).comp hsum
  have h0: Tendsto (fun A:Finset Label=>L (∑r∈A,f r)) atTop (𝓝 (0:ℂ)):=by
    simp_rw [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht h0

theorem screenCross_projection_remainder_zero(n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C):
    screenCross n γ a (screenP n γ v) (v-screenP n γ v)=0:=by
  have e:screenP n γ v=∑k:MagIx n,
      ⟪minimalMagnetic n (γ*((n:ℝ)/2)) k,v⟫_ℂ•minimalMagnetic n (γ*((n:ℝ)/2)) k:=by
    unfold screenP actualMagneticProjector
    simp_rw [screen_translation_one]
  nth_rw 1 [e]
  rw [screenCross_sum_left _ n γ a ha]
  apply Finset.sum_eq_zero
  intro k _
  have h:=screenCross_minimal_orthogonal n γ a ha k (v-screenP n γ v) (by
    intro j
    simpa only [screen_translation_one] using screenP_remainder_coeff n γ v j)
  rw [screenCross_smul_left,h,mul_zero]

/-- Exact P/orthogonal decomposition of the actual screened form at
every true physical principal plane vector, before the Green limit. -/
theorem screenForm_projection_split_eq(n:ℕ)(γ a:ℝ)(ha:1<a)(v:L2C):
    screenForm n γ a v=screenForm n γ a (screenP n γ v)+screenForm n γ a (v-screenP n γ v):=by
  let p:=screenP n γ v
  let r:=v-p
  have e:p+r=v:=by unfold r;abel
  have hpr:screenCross n γ a p r=0:=screenCross_projection_remainder_zero n γ a ha v
  have hrp:screenCross n γ a r p=0:=by rw [←screenCross_star n γ a ha p r,hpr,star_zero]
  have hc:screenCross n γ a v v=screenCross n γ a p p+screenCross n γ a r r:=by
    rw [←e,screenCross_add_left n γ a ha,screenCross_add_right n γ a ha,
      screenCross_add_right n γ a ha,hpr,hrp,add_zero,zero_add]
  rw [screenCross_diag,screenCross_diag,screenCross_diag,←Complex.ofReal_add] at hc
  exact Complex.ofReal_injective hc

#print axioms screenCross_minimal_orthogonal
#print axioms screenForm_projection_split_eq
end
end LQG.SpinFoam.Magnetic
