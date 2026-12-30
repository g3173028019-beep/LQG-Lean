import LQG.Phenomenology.HorizonAnyPhysicalWindow
import LQG.Phenomenology.RotatingHorizonMacroscopicBracket

/-! # Actual marked rotating sectors at finite experimental area resolution
A real spin-c/2 return puncture takes an unmarked *shell* into the marked
shell of the same thickness. This gives eventual nonemptiness and a positive
entropy lower slope at any angular density below the kinematic ceiling. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Filter
open scoped Topology
noncomputable section

theorem marked_return_window {k c:ℕ}(hc:c≤k){A u W:ℝ}(hu:0<u)(hW:0≤W):
    shellCount k u hu (A-colorArea u c) W 0≤shellCount k u hu A W c:=by
  cases c with
  | zero=>simp [colorArea]
  | succ c=>
    have H:=insert_edge_shell (c:=c+1) (a:=c+1) (j:=0) (by omega) hc (Nat.zero_le _) (A:=A) hu hW
    simpa [output,low] using H

theorem resolved_marked_lower {ι:Type*}{l:Filter ι}{A:ι→ℝ}{c k:ι→ℕ}{v u β W:ℝ}
    (hu:0<u)(hb:0<β)(hr:classicalPressure u β=1)(hW:0<W)
    (hA:Tendsto A l atTop)(hk:Tendsto k l atTop)(hc:∀ᶠ i in l,c i≤k i)
    (hv:Tendsto (fun i=>(c i:ℝ)/A i) l (𝓝 v))(hv1:u*v<1):
    (∀ᶠ i in l,0<shellCount (k i) u hu (A i) W (c i)) ∧
    ∀ b<β*(1-u*v),∀ᶠ i in l,b<log (shellCount (k i) u hu (A i) W (c i))/A i:=by
  let B(i:ι):ℝ:=A i-colorArea u (c i)
  have hratio:Tendsto (fun i=>B i/A i) l (𝓝 (1-u*v)):=by
    have h:=(tendsto_const_nhds (x:=(1:ℝ))).sub (marked_fraction hu hA hv)
    apply h.congr';filter_upwards [hA.eventually_gt_atTop 0] with i hi;unfold B;rw [sub_div,div_self hi.ne']
  have hB:Tendsto B l atTop:=by
    have hz:0<(1-u*v)/2:=by linarith
    apply tendsto_atTop_mono' l _ ((tendsto_const_mul_atTop_of_pos hz).mpr hA)
    filter_upwards [hratio.eventually_const_lt (show (1-u*v)/2<1-u*v by linarith),hA.eventually_gt_atTop 0] with i hi ha
    exact ((lt_div_iff₀ ha).mp hi).le
  obtain ⟨D,H⟩:=narrow_nonempty hu hW
  have cmp:∀ᶠ i in l,0<shellCount (k i) u hu (B i) W 0 ∧
      shellCount (k i) u hu (B i) W 0≤shellCount (k i) u hu (A i) W (c i):=by
    filter_upwards [hB.eventually_ge_atTop D,hk.eventually_ge_atTop 2,hc] with i hi K ci
    exact ⟨H _ K _ hi,marked_return_window ci hu hW.le⟩
  refine ⟨cmp.mono (fun _ h=>h.1.trans_le h.2),?_⟩
  intro b h
  have f:=((physical_window_law hB hk hu hb hr hW).mul hratio).eventually_const_lt h
  filter_upwards [f,cmp,hB.eventually_gt_atTop 0,hA.eventually_gt_atTop 0] with i hi P bi ai
  have s:log (shellCount (k i) u hu (B i) W 0)/B i*(B i/A i)=log (shellCount (k i) u hu (B i) W 0)/A i:=by field_simp [bi.ne']
  rw [s] at hi;exact hi.trans_le (div_le_div_of_nonneg_right (log_le_log P.1 P.2) ai.le)

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.resolved_marked_lower
