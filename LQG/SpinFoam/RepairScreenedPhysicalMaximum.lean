import LQG.SpinFoam.RepairScreenedForm
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Finset Set LightlikePort
open scoped InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 150000

/-- Use the true original resolvent averaging and physical screened
block split. The only hypothesis here is the explicit physical
split proved separately on the actual compact minimal block. -/
theorem screened_physical_max_from_walk(n:ℕ)(γ a C:ℝ)(ha:1<a)(hC:0≤C)
    (split:∀v:L2C,‖v‖=1→∃w:L2C,‖w‖=1∧
      screenForm n γ a v≤C*screenEnergy n γ 1 v+screenForm n γ a w*(1-screenEnergy n γ 1 v))
    (walk:∀b:ℝ,a<b→∀v:L2C,
      (∫⁻G:Frame,ENNReal.ofReal (screenWeight b G*
      (screenEnergy n γ 1 (screenU n γ G⁻¹ v)+(b^2-a^2)*screenForm n γ a (screenU n γ G⁻¹ v))) ∂screenHaar)=ENNReal.ofReal (screenForm n γ a v))
    (v:L2C)(hv:‖v‖=1):screenForm n γ a v≤C:=by
  let S:Set ℝ:=Set.range fun w:{w:L2C//‖w‖=1}=>screenForm n γ a w.val
  let M:=sSup S
  have hB:BddAbove S:=by
    refine ⟨1/(a^2-1),?_⟩
    rintro z ⟨w,rfl⟩
    exact (screenForm_upper n γ a ha w.val).trans_eq (by rw [w.property,one_pow])
  have hN:S.Nonempty:=⟨screenForm n γ a v,⟨⟨v,hv⟩,rfl⟩⟩
  have hup(w:L2C)(hw:‖w‖=1):screenForm n γ a w≤M:=le_csSup hB ⟨⟨w,hw⟩,rfl⟩
  suffices hMC:M≤C from (hup v hv).trans hMC
  by_contra! hMC
  let d:=1/(M-C)
  let b:=Real.sqrt (a^2+d)
  have hd:0<d:=one_div_pos.mpr (sub_pos.mpr hMC)
  have hM:0<M:=hC.trans_lt hMC
  have hb2:b^2=a^2+d:=Real.sq_sqrt (by positivity)
  have hab:a<b:=by
    have hb:0≤b:=Real.sqrt_nonneg _
    apply (sq_lt_sq₀ (by linarith : 0≤a) hb).mp
    rw [hb2]
    linarith
  have hb:1<b:=ha.trans hab
  have hbd:b^2-a^2=d:=by linarith
  have hδ:0<b^2-1:=by nlinarith
  have he:d*(M-C)=1:=div_mul_cancel₀ _ (sub_ne_zero.mpr hMC.ne')
  have step(w:L2C)(hw:‖w‖=1):
       screenEnergy n γ 1 w+d*screenForm n γ a w≤d*M:=by
    let p:=screenEnergy n γ 1 w
    have hp:0≤p:=screenEnergy_nonneg n γ 1 w
    have hp1:p≤1:= (screenEnergy_bound n γ 1 w).trans_eq (by rw [hw,one_pow])
    obtain ⟨u,hu,hs⟩:=split w hw
    have h:=hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hup u hu) (sub_nonneg.mpr hp1)))
    change p+d*screenForm n γ a w≤_
    calc
      _≤p+d*(C*p+M*(1-p)):=add_le_add le_rfl (mul_le_mul_of_nonneg_left h hd.le)
      _=_:=by linear_combination -p*he
  have hbound(w:L2C)(hw:‖w‖=1):screenForm n γ a w≤d*M/(b^2-1):=by
    have hWalk:=walk b hab w
    rw [hbd] at hWalk
    have hDom(G:Frame):ENNReal.ofReal (screenWeight b G*
      (screenEnergy n γ 1 (screenU n γ G⁻¹ w)+d*screenForm n γ a (screenU n γ G⁻¹ w)))≤
      ENNReal.ofReal (screenWeight b G*(d*M)):=ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (step _ (by rw [screenU_norm,hw])) (screened_weight_nonneg b G))
    have hLe:=lintegral_mono hDom (μ:=screenHaar)
    rw [hWalk,←ofReal_integral_eq_lintegral_ofReal ((screenWeight_integrable b hb).mul_const _)
      (Eventually.of_forall fun G=>mul_nonneg (screened_weight_nonneg b G) (mul_nonneg hd.le hM.le)),
      integral_mul_const,actual_screen_mass b hb] at hLe
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    convert hLe using 1 <;> ring
  have hs:M≤d*M/(b^2-1):=csSup_le hN (by rintro z ⟨w,rfl⟩;exact hbound w.val w.property)
  have h:= (le_div_iff₀ hδ).1 hs
  have hdlt:0<(a^2-1)*M:=mul_pos (by nlinarith) hM
  rw [hb2] at h
  nlinarith


#print axioms screened_physical_max_from_walk
end
end LQG.SpinFoam.Magnetic
