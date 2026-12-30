import LQG.Continuum.LocalVacuumCost
/-! An explicit volume-uniform vacancy bound for actual correlated 4d face
weights. We use only one family of plaquettes for the UV damping; every
single corner, including on these faces, stays in the joint Haar majorant. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped ENNReal Topology
namespace LQG.Continuum.CubeStar
open BoostRadial BoostJet HanFace CenterResidue LQG.SpinFoam LQG.SpinFoam.LightlikePort
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem site_face_discount {t:ℝ}(ht:t∈band)(δ:Axis→V)(v:V)(g:ℝ)(x:Field V){m:ℕ}(hm:1  ≤  m)(d:Plane):
 ‖faceIntegral (3*m+1) (t^3/4) g (loopFrames δ v d x)‖ₑ  ≤ 
 ((loopFrames δ v d x).map kernel).prod*(if d=0 then discount m (x v) else 1):=by
  rw [←major_as_edges,←ofReal_norm]
  split_ifs with h
  · subst d
    have loop:loopFrames δ v 0 x=cornerFn δ v 0 0 x::(List.ofFn fun k:Fin 3=>cornerFn δ v 0 k.succ x):=by
      simp only [loopFrames,List.map_ofFn];rw [List.ofFn_succ];rfl
    have e:cornerFn δ v 0 0 x=(x v 1)⁻¹:=by change ((x (v+0) 1)⁻¹*1)=_;simp
    have r:rDist (cornerFn δ v 0 0 x)=rDist (x v 1):=by rw [e];unfold rDist;rw [inv_coshDist]
    rw [loop,discount,discount_correct,←r,←ENNReal.ofReal_mul (major_range _).1.le]
    apply ENNReal.ofReal_le_ofReal;exact retained_decay ht hm g _ _
  · rw [mul_one]
    exact ENNReal.ofReal_le_ofReal (face_majorized _ (by omega) _ _ (band_switch ht).1 _)
theorem extensive_density {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(x:Field V){m:ℕ}(hm:1  ≤  m):
 ‖amplitude δ (3*m+1) (t^3/4) g x‖ₑ  ≤  ∏v:V,cappedStar m (x v):=by
  unfold amplitude;rw [norm_prodE];simp_rw [norm_prodE]
  calc _ ≤ ∏v:V,∏d:Plane,((loopFrames δ v d x).map kernel).prod*(if d=0 then discount m (x v) else 1):=by
          apply Finset.prod_le_prod;intro v _;apply Finset.prod_le_prod;intro d _
          exact site_face_discount ht δ v g x hm d
       _=_:=by
         simp_rw [prod_mul_distrib]
         have P:(∏v:V,∏d:Plane,((loopFrames δ v d x).map kernel).prod)=∏v:V,star kernel (x v):=by
           simp_rw [corner_product];exact periodic_cover δ (fun v e=>edgeValue kernel (pin (x v)) e)
         rw [P];simp [cappedStar,prod_mul_distrib]
theorem volume_bound {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1  ≤  m):
 (∫⁻ x,‖amplitude δ (3*m+1) (t^3/4) g x‖ₑ ∂siteMeasure V)  ≤  siteCost m^(Fintype.card V):=by
  apply (lintegral_mono (fun x=>extensive_density ht δ g x hm)).trans_eq
  exact repeated_sites starHaar (cappedStar m) (capped_meas m)
/-- Whatever the box size, coupling parameters in the band or Immirzi
parameter, the absolute mass eventually falls below any fixed per-site price. -/
theorem all_volumes {a:ℝ≥0∞}(ha:0<a):∀ᶠ m:ℕ in atTop,
 ∀(N:ℕ)[NeZero N](t:ℝ),t∈band→∀g:ℝ,
 (∫⁻x,‖amplitude (step N) (3*m+1) (t^3/4) g x‖ₑ ∂siteMeasure (Torus N))  ≤  a^(N^4):=by
  filter_upwards [eventually_ge_atTop 1,local_cost_zero.eventually (gt_mem_nhds ha)] with m hm hs
  intro N _ t ht g
  have D:=volume_bound ht (step N) g hm
  have C:Fintype.card (Torus N)=N^4:=by simp [Torus,Fintype.card_fun]
  rw [C] at D
  exact D.trans (pow_le_pow_left' hs.le _)
#print axioms volume_bound
#print axioms all_volumes
end LQG.Continuum.CubeStar
