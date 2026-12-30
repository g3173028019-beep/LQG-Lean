import LQG.SpinFoam.ShiftedCompactCoefficient
/-! For a full Haar group packet, all CP¹ spinors uncut, its continuation
of the 44-real-dimensional Hessian is chosen once, independently of all
finite principal-label shifts. Only the value of the order-one insertion
at the physical saddle changes. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Metric Set Filter MeasureTheory Finset AngularTriangle.Projective.Resolved
open scoped ContDiff Topology
noncomputable section
def shiftedPatch(S:CriticalConfiguration)(γ:ℝ)(δ:Face→ℝ)(W:(Fin 4→Frame)→ℝ)(m:ℕ):ℂ:=
  spinFactors γ S.D.twoSpin m*(∫G,(W G:ℂ)*bare4 S.D (drifting (shiftLabel γ 0 S.D) δ m) m G ∂haar4)
lemma eventually_transfer(P C:ℂ)(pu:‖P‖=1)(γ:ℝ)(n:Face→ℕ)(u v l:ℕ→ℂ)(eq:∀ᶠ m:ℕ in atTop,v m=P^m*l m)
    (error:Tendsto (fun m:ℕ=>(m:ℂ)^22*(u m-v m)) atTop (𝓝 0))
    (lead:Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ n m*l m)) atTop (𝓝 C)):
    Tendsto (fun m:ℕ=>(m:ℂ)^12*(spinFactors γ n m*u m)-P^m*C) atTop (𝓝 0):=by
  apply coefficient_transfer P C pu γ n u (fun m=>P^m*l m) l (fun _=>rfl) _ lead
  apply error.congr';filter_upwards [eq] with m same;rw [same]
set_option maxHeartbeats 350000 in
theorem moving_saddle(S:CriticalConfiguration)(γ:ℝ)(base:S.D.frame 0=1)(st:StationaryData (shiftLabel γ 0 S.D) S.D)(cover:RapidityCover S.D.frame):
    let p:=shiftLabel γ 0 S.D
    ∃a:ℂ,a≠0 ∧ a^2=(↑Real.pi:ℂ)^44/(-(saddleMatrix S p)).det ∧ S.fresnelWeight γ a≠0 ∧
      ∀O:Set (Fin 4→Frame),O∈𝓝 S.reference→∃W:(Fin 4→Frame)→ℝ,Measurable W ∧ (∀G,0≤W G ∧ W G≤1) ∧ Function.support W⊆O ∧ W=ᶠ[𝓝 S.reference] 1 ∧
      ∀δ:Face→ℝ,Tendsto (fun m:ℕ=>(m:ℂ)^12*S.shiftedPatch γ δ W m-(labelledVertex p S.D)^m*(S.insertion δ 0*S.fresnelWeight γ a)) atTop (𝓝 0):=by
  let p:=shiftLabel γ 0 S.D
  obtain ⟨a,an,det,d,dp,H⟩:=S.insertion_weight γ st cover
  obtain ⟨b,bs,br,bd,on⟩:=smooth_plateau (E:=ℂ) dp
  let windows:=fun _:Face=>b
  obtain ⟨U,op,ref,HE⟩:=moving_angular_aft_haar S.D S.positive S.reference (half_pos dp)
  have done(O:Set (Fin 4→Frame))(o:O∈𝓝 S.reference):
      ∃W:(Fin 4→Frame)→ℝ,Measurable W ∧ (∀G,0≤W G ∧ W G≤1) ∧ Function.support W⊆O ∧ W=ᶠ[𝓝 S.reference] 1 ∧ S.fresnelWeight γ a≠0 ∧
      ∀δ:Face→ℝ,Tendsto (fun m:ℕ=>(m:ℂ)^12*S.shiftedPatch γ δ W m-(labelledVertex p S.D)^m*(S.insertion δ 0*S.fresnelWeight γ a)) atTop (𝓝 0):=by
    obtain ⟨A,asmooth,rg,plat,asub,strip,domain⟩:=S.group_plateau dp (Filter.inter_mem o (op.mem_nhds ref))
    let W:=S.groupWindow A
    have wm:Measurable W:=S.window_meas asmooth.continuous.measurable
    have wb:=S.window_range rg
    have wμ:Measurable (fun G=>(W G:ℂ)):=Complex.continuous_ofReal.measurable.comp wm
    have small:Function.support (fun G=>(W G:ℂ))⊆U:=by intro G h;exact (domain (show W G≠0 from fun z=>h (by simp [z]))).2
    have hh(δ:Face→ℝ):=HE (fun G=>(W G:ℂ)) wμ (fun G=>by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤W G from (wb G).1)];exact (wb G).2) small windows (fun _=>bs.continuous) (fun _=>bd) (fun _ z hz=>on z (by simpa [mem_closedBall,dist_zero_right] using hz.le)) 22 (drifting p δ)
    have sm:=box_smooth asmooth (fun _:Face=>bs)
    have sub:=box_tsupport dp asub (fun _:Face=>br)
    have hc:HasCompactSupport (jointWindow A windows):=(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) sub
    have oneA:A 0=1:=plat.self_of_nhds
    have oneb:b 0=1:=on 0 (mem_closedBall_self (half_pos dp).le)
    have unit:jointWindow A windows 0=1:=by simp [jointWindow,faceWeights,windows,oneA,oneb]
    obtain ⟨nz,L⟩:=H (jointWindow A windows) sm hc sub unit
    refine ⟨W,wm,wb,fun _ h=>(domain h).1,S.window_plateau plat,nz,?_⟩;intro δ
    apply eventually_transfer (labelledVertex p S.D) _ (S.phase_unit p) γ S.D.twoSpin _ _ _ _ (hh δ) (L δ)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m mp
    rw [S.local_exact base (drifting p δ m) m windows (fun _=>bs.continuous.measurable) A asmooth.continuous.measurable strip sm.continuous hc,S.shifted_local p δ m mp]
  obtain ⟨_,_,_,_,_,nz,_⟩:=done univ univ_mem
  refine ⟨a,an,det,nz,?_⟩;intro O o
  obtain ⟨W,m,rg,s,b,_,L⟩:=done O o;exact ⟨W,m,rg,s,b,L⟩
#print axioms moving_saddle
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
