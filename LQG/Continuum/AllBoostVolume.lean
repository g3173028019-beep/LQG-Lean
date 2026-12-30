import LQG.Continuum.SimultaneousCorners
import LQG.Continuum.LocalVacuumCost
/-! All four corners of every face damp at large microscopic cap. At a
four-dimensional vertex three disjoint spanning paths convert all-edge
damping into a seventh power of a single, explicitly radial Haar integral. -/
noncomputable section
open Filter Finset MeasureTheory Real
open scoped ENNReal Topology
namespace LQG.Continuum.CubeStar
open BoostRadial BoostJet HanFace CenterResidue LQG.SpinFoam LQG.SpinFoam.LightlikePort
def halfEnvelope (u:ℝ):ℝ:=max (1-(2/3)*(u-1)/(u+1)) floorQ
theorem half_eq (G:Frame):halfEnvelope (coshDist G)=qFrame G:=by
  have H:=congrArg (fun z:ℝ=>max z floorQ) (discount_correct G)
  unfold radialDiscount dampingWord at H
  simpa only [halfEnvelope,qFrame,max_assoc,max_eq_right (show CenterResidue.rate ≤ floorQ by norm_num [CenterResidue.rate,tilt,floorQ])] using H
def kth (m:ℕ)(G:Frame):ℝ≥0∞:=kernel G*(ENNReal.ofReal (halfEnvelope (coshDist G)))^m
def oneRadialCost (m:ℕ):ℝ≥0∞:=∫⁻G,(kth m G)^3 ∂haarC
def prefactor:ℝ≥0∞:=ENNReal.ofReal (2*Angular.momentBound)
theorem kth_meas (m:ℕ):Measurable (kth m):=by
  unfold kth halfEnvelope;have H:=continuous_coshDist.measurable
  exact kernel_meas.mul ((ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const _)
theorem kth_one (m:ℕ)(G:Frame):kth m G ≤ 1:=by
  have k:kernel G ≤ 1:=by
    change ENNReal.ofReal (min 1 _) ≤ 1
    exact_mod_cast ENNReal.ofReal_le_ofReal (min_le_left (1:ℝ) (32/(1+coshDist G)))
  exact (mul_le_mul' k (pow_le_one' (by rw [half_eq];exact_mod_cast ENNReal.ofReal_le_ofReal (q_range G).2) _)).trans_eq (one_mul _)
theorem kth_inv (m:ℕ)(g:Frame):kth m g⁻¹=kth m g:=by unfold kth;rw [kernel_inv,inv_coshDist]
theorem all_as_edges (m:ℕ)(xs:List Frame):
 ENNReal.ofReal (major xs*(qWord xs)^m)=(xs.map (kth m)).prod:=by
  induction xs with
  | nil=>simp [major,qWord]
  | cons G xs ih=>
    change ENNReal.ofReal ((cap G*major xs)*(qFrame G*qWord xs)^m)=kth m G*(xs.map (kth m)).prod
    rw [←ih,kth,half_eq,mul_pow,show ((cap G*major xs)*(qFrame G^m*qWord xs^m))=
      (cap G*qFrame G^m)*(major xs*qWord xs^m) by ring]
    rw [ENNReal.ofReal_mul (mul_nonneg (cap_pos _).le (pow_nonneg (q_range _).1 _)),
        ENNReal.ofReal_mul (cap_pos _).le,ENNReal.ofReal_pow (q_range _).1];rfl
theorem new_corner (m:ℕ){V:Type*}[AddCommGroup V](δ:Axis→V)(v:V)(d:Plane)(x:Field V):
 ((loopFrames δ v d x).map (kth m)).prod=
 ∏k:Fin 4,edgeValue (kth m) (pin (x (v+siteStep δ d k))) (edgeTable (d,k)):=by
  simp only [loopFrames,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  apply prod_congr rfl;intro k _
  exact (canon_value (kth_inv m) (pin (x (v+siteStep δ d k))) (corner d k).1 (corner d k).2).symm
variable {V:Type*}[AddCommGroup V][Fintype V]
theorem all_density {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ)(x:Field V){m:ℕ}(hm:1  ≤  m):
 ‖amplitude δ (3*m+1) (t^3/4) g x‖ₑ ≤ ∏v:V,prefactor^6*star (kth m) (x v):=by
  unfold amplitude;rw [norm_prodE];simp_rw [norm_prodE]
  have oneFace (v:V)(d:Plane):‖faceIntegral (3*m+1) (t^3/4) g (loopFrames δ v d x)‖ₑ ≤ prefactor*((loopFrames δ v d x).map (kth m)).prod:=by
    let f:=loopFrames δ v d x
    have L:f.length=4:=by simp [f,loopFrames]
    rw [←ofReal_norm,←all_as_edges,prefactor,←ENNReal.ofReal_mul (mul_nonneg (by norm_num) Angular.momentBound_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    exact (all_corners ht hm g f L).trans_eq (by ring)
  calc _ ≤ ∏v:V,∏d:Plane,prefactor*((loopFrames δ v d x).map (kth m)).prod:=by
          apply Finset.prod_le_prod;intro v _;apply Finset.prod_le_prod;intro d _;exact oneFace v d
       _=_:=by
         simp_rw [prod_mul_distrib]
         have P:(∏v:V,∏d:Plane,((loopFrames δ v d x).map (kth m)).prod)=∏v:V,star (kth m) (x v):=by
           simp_rw [new_corner];exact periodic_cover δ (fun v e=>edgeValue (kth m) (pin (x v)) e)
         rw [P];simp [Plane]
theorem all_volume_radial {t:ℝ}(ht:t∈band)(δ:Axis→V)(g:ℝ){m:ℕ}(hm:1  ≤  m):
 (∫⁻x,‖amplitude δ (3*m+1) (t^3/4) g x‖ₑ ∂siteMeasure V) ≤ 
 (prefactor^6*(3*(oneRadialCost m)^7))^(Fintype.card V):=by
  have S:Measurable (star (kth m):Config→ℝ≥0∞):=by
    apply Finset.measurable_prod;intro e _;exact (kth_meas m).comp (G_meas e)
  apply (lintegral_mono (fun x=>all_density ht δ g x hm)).trans
  unfold siteMeasure;rw [repeated_sites (V:=V) starHaar (fun y:Config=>prefactor^6*star (kth m) y) (measurable_const.mul S),lintegral_const_mul _ S]
  apply pow_le_pow_left';apply mul_le_mul' le_rfl
  have h:=joint_majorant haarC (kth m) (kth_meas m) (kth_one m) (kth_inv m)
  exact h.trans_eq (by unfold oneRadialCost;ring)
#print axioms all_volume_radial
end LQG.Continuum.CubeStar
