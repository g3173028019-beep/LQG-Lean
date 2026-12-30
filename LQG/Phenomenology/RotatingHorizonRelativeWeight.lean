import LQG.Phenomenology.RotatingHorizonExtensivePenalty

/-! # Comparison to independently counted nonrotating microstates
Subexponential uncertainty in the denominator cannot swamp the strict
macroscopic tilt loss. On every diverging real area / integer-level schedule,
the combined count of all high-rotation sectors is exponentially small
*relative to the actual vacuum count*, including when the numerator vanishes. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter Set
open scoped Topology
noncomputable section

theorem relative_rotation_bound {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k:ι→ℕ}(hA:Tendsto A l atTop)(hk:Tendsto k l atTop)
    {u β v:ℝ}(hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hv:0<v):
    ∃ ε C:ℝ,0<ε ∧ 0<C ∧ ∀ᶠ i in l,
      (macroCount (k i) u hu v (A i):ℝ)/(micro (k i) u hu (A i) 0:ℝ)≤C*exp (-ε*A i):=by
  obtain ⟨ε,C,hε,hC,HM⟩:=macroscopic_suppression hu hb hr hv
  refine ⟨ε/2,C,by positivity,hC,?_⟩
  have hvac:=joint_entropy_rate hA hk hu hb hr
  filter_upwards [hvac.eventually_const_lt (show β-ε/2<β by linarith),hA.eventually_gt_atTop 0] with i he hp
  let D:ℝ:=(micro (k i) u hu (A i) 0:ℝ)
  have hd:0<D:=lt_of_lt_of_le (by norm_num) (micro_vac_pos _ hu hp.le)
  have hz:exp ((β-ε/2)*A i)≤D:=by
    rw [←exp_log hd];exact exp_le_exp.mpr ((lt_div_iff₀ hp).mp he).le
  rw [div_le_iff₀ hd]
  calc _≤C*exp ((β-ε)*A i):=HM _ _ hp.le
       _=C*exp (-(ε/2)*A i)*exp ((β-ε/2)*A i):=by rw [mul_assoc,←exp_add];congr 2;ring
       _≤_:=mul_le_mul_of_nonneg_left hz (by positivity)

theorem relative_rotation_zero {ι:Type*}{l:Filter ι}{A:ι→ℝ}{k:ι→ℕ}(hA:Tendsto A l atTop)(hk:Tendsto k l atTop)
    {u v:ℝ}(hu:0<u)(hv:0<v):
    Tendsto (fun i=>(macroCount (k i) u hu v (A i):ℝ)/(micro (k i) u hu (A i) 0:ℝ)) l (𝓝 0):=by
  obtain ⟨β,⟨hb,hr⟩,_⟩:=classical_root_exists_unique hu
  obtain ⟨ε,C,hε,hC,H⟩:=relative_rotation_bound hA hk hu hb hr hv
  have h:Tendsto (fun i=> -ε*A i) l atBot:=(tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hε)).mpr hA
  apply squeeze_zero' (.of_forall fun _=>by positivity) H
  simpa using (tendsto_exp_atBot.comp h).const_mul C

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.relative_rotation_zero
