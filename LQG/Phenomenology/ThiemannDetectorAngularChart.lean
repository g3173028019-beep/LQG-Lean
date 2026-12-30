import LQG.Phenomenology.ThiemannDetectorSpectralRow
import LQG.Phenomenology.ThiemannVolumeGREnd

/-! # Actual normalized holonomy modes and the two physical angular ranges
The integration variable in the spectral rows is not an auxiliary
coordinate: the ranges fill [π/2,π) with the source's two matched modes. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW Real MeasureTheory Filter Set
open scoped Topology
noncomputable section
local instance :Fact (0<Real.pi):=⟨Real.pi_pos⟩

def realAngular(M:Model)(b k:ℝ)(z:BCircle):ℝ:=
  let y:=cotRadius M z
  if y≤1 then modeScale k*polU b k*penetration k (arcsin y)
  else modeScale k*(polU b k*cos (k*arcosh y)-polV b k*sin (k*arcosh y))

theorem inB_physical(M:Model)(x:ℝ):innerB M x=physicalB M false (wall-x):=by
  simp [physicalB,innerB,wall,cos_sub]
theorem inner_range (M:Model):innerB M '' Ioc (0:ℝ) wall=Ioc (π/2) (wallB M):=by
  have C:Continuous (innerB M):=continuous_iff_continuousAt.mpr fun x=>(innerB_D M x).continuousAt
  have P:StrictMonoOn (innerB M) (Icc 0 wall):=by
    intro x hx y hy hxy
    have H(z:ℝ)(hz:z∈Icc 0 wall):z∈Icc (-(π/2)) (π/2):=⟨by linarith [hz.1,pi_pos],hz.2⟩
    exact add_lt_add_right (arctan_strictMono (mul_lt_mul_of_pos_left (strictMonoOn_sin (H x hx) (H y hy) hxy) M.γ_pos)) _
  simpa only [innerB,wall,Real.sin_pi_div_two,Real.sin_zero,mul_zero,Real.arctan_zero,add_zero,mul_one,wallB] using C.continuousOn.image_Ioc_of_strictMonoOn wall_pos.le P

theorem outer_mono (M:Model):StrictMonoOn (physicalB M true) (Ici 0):=by
  intro x hx y hy hxy
  apply add_lt_add_right
  exact arctan_strictMono (mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.mpr (by simpa only [abs_of_nonneg (show 0≤x from hx),abs_of_nonneg (show 0≤y from hy)] using hxy)) M.γ_pos)
theorem outer_range (M:Model):physicalB M true '' Ioi (0:ℝ)=Ioo (wallB M) π:=by
  have C:Continuous (physicalB M true):=continuous_iff_continuousAt.mpr fun t=>(outerB_D M t).continuousAt
  have Z:physicalB M true 0=wallB M:=by simp [physicalB,wallB]
  ext y;constructor
  · rintro ⟨t,(ht:0<t),rfl⟩
    refine ⟨Z ▸ (outer_mono M (show (0:ℝ)∈Ici (0:ℝ) from by simp) (show t∈Ici 0 from ht.le) ht),?_⟩
    dsimp [physicalB];linarith [arctan_lt_pi_div_two (M.γ*cosh t)]
  · intro hy
    have L:Tendsto (fun t:ℝ=>dist (physicalB M true t) π) atTop (𝓝 0):=
      squeeze_zero (fun _=>dist_nonneg) (fun t=>by simpa only [Real.dist_eq] using gr_end_bound M t) (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2/M.γ))
    obtain ⟨T,p,q⟩:=((eventually_ge_atTop (0:ℝ)).and (L.eventually (gt_mem_nhds (sub_pos.mpr hy.2)))).exists
    have yT:y<physicalB M true T:=by rw [Real.dist_eq,abs_lt] at q;linarith [q.1]
    have Y:y∈Ioc (physicalB M true 0) (physicalB M true T):=⟨Z ▸ hy.1,yT.le⟩
    obtain ⟨t,ht,r⟩:=intermediate_value_Ioc p C.continuousOn Y
    exact ⟨t,ht.1,r⟩

theorem angular_inside (M:Model)(b k:ℝ){x:ℝ}(hx:x∈Icc (0:ℝ) wall):
    realAngular M b k (innerB M x:BCircle)=modeScale k*polU b k*penetration k x:=by
  have hs:0≤sin x:=sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by unfold wall;linarith [pi_pos]))
  rw [inB_physical,realAngular,radius_angle M (inside_regular M false _),cot_physicalB]
  simp only [Bool.false_eq_true,ite_false,innerY,sub_sub_cancel,abs_mul,abs_neg,abs_of_pos M.γ_pos,abs_of_nonneg hs,mul_div_cancel_left₀ _ M.γ_pos.ne',if_pos (sin_le_one _)]
  rw [arcsin_sin (by linarith [pi_pos,hx.1]) hx.2]

theorem angular_outside (M:Model)(b k:ℝ){t:ℝ}(ht:0<t):
    realAngular M b k (physicalB M true t:BCircle)=
      modeScale k*(polU b k*cos (k*t)-polV b k*sin (k*t)):=by
  rw [realAngular,radius_angle M (inside_regular M true _),cot_physicalB]
  simp only [ite_true,outerY,add_sub_cancel_left,abs_mul,abs_neg,abs_of_pos M.γ_pos,abs_of_pos (cosh_pos _),mul_div_cancel_left₀ _ M.γ_pos.ne',if_neg (not_le.mpr (one_lt_cosh.mpr ht.ne')),arcosh_cosh ht.le]

theorem angular_even (M:Model)(b k:ℝ)(z:BCircle):realAngular M b k (-z)=realAngular M b k z:=by simp only [realAngular,cotRadius,cchar_even]
theorem angular_meas (M:Model)(b k:ℝ):Measurable (realAngular M b k):=by
  have R:Measurable (cotRadius M):=by unfold cotRadius;have C:=cchar_cont.measurable;fun_prop
  unfold realAngular;apply Measurable.ite (measurableSet_le R measurable_const)
  · unfold penetration;fun_prop
  · unfold Real.arcosh;fun_prop

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.angular_outside
