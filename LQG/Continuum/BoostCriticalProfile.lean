import LQG.Continuum.BoostCondensateLimit
import LQG.Continuum.PathGaussian
/-! Actual nonlinear normalized face response in the m⁻¹/² field window.
The limit is derived after doing the spin sum and the exact noncompact
magnetic integrals. It does not assume the convergence of a Taylor jet
at a moving cutoff. Han arXiv:2612.40411v1 (12)-(14), (35)-(43). -/
noncomputable section
open Filter Complex Finset
open scoped Topology
namespace LQG.Continuum.BoostJet
def actionRay (g:ℝ)(xs:List Insertion):ℝ:=
    (∑i:Fin 3,(xyz (sumAxis g xs) i)^2)/8+(1+g^2)*sumDamping xs/4
theorem actionRay_nonneg (g:ℝ)(xs:List Insertion):0 ≤ actionRay g xs:=by
  have b:0 ≤ sumDamping xs:=by
    unfold sumDamping;apply List.sum_nonneg;intro a ha
    obtain ⟨s,_,rfl⟩:=List.mem_map.mp ha;unfold Insertion.damping;split_ifs <;> positivity
  unfold actionRay
  exact add_nonneg (div_nonneg (Finset.sum_nonneg (fun i _=>sq_nonneg _)) (by norm_num)) (div_nonneg (mul_nonneg (by positivity) b) (by norm_num))
theorem half_power_profile (g y:ℝ)(xs:List Insertion):
    Tendsto (fun m:ℕ=>strandShape 0 g xs (y/Real.sqrt m)^m) atTop
      (𝓝 ((Real.exp (-(y^2)*actionRay g xs):ℝ):ℂ)):=by
  let P:=wordTrace (n:=1) (by decide) g xs
  obtain ⟨v,d⟩:=strand_at_zero (n:=1) (by decide) g xs
  have h:=Path.power_limit P v d y
  have F:P.a 0=(( -2*actionRay g xs:ℝ):ℂ):=by
    rw [show P.a 0=(wordTrace (n:=1) (by decide) g xs).a 0 by rfl,euclidean_hessian]
    unfold actionRay;push_cast;ring
  rw [F,show (y:ℂ)^2*((-2*actionRay g xs:ℝ):ℂ)/2=((-y^2*actionRay g xs:ℝ):ℂ) by push_cast;ring,← Complex.ofReal_exp] at h
  exact h
theorem all_spin_critical_profile {l:ℝ} (hl:0<l) (hs:(9:ℝ)^3<(4:ℝ)^8*l^5)
    (g y:ℝ)(xs:List Insertion):
    Tendsto (fun m:ℕ=>(normalized (3*m+1) l g xs).val (y/Real.sqrt m)) atTop
      (𝓝 ((Real.exp (-(y^2)*actionRay g xs):ℝ):ℂ)):=by
  have z:Tendsto (fun m:ℕ=>y/Real.sqrt m) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [sub_add_cancel,zero_add] using (condensate_along hl hs g xs z).add (half_power_profile g y xs)
#print axioms all_spin_critical_profile
end LQG.Continuum.BoostJet
