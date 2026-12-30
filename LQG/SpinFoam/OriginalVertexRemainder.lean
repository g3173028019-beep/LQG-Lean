import LQG.SpinFoam.ReggePatchPartition

/-! The original complex four-Haar EPRL group integral equals the sum
of its 32 signed, group-localized patches modulo a remainder smaller than
any inverse polynomial, before the ten face dimensions are restored. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Filter MeasureTheory Finset GroupHessian Benchmark
open scoped Topology ENNReal
noncomputable section
def rawVertex(p:Face→ℝ)(m:ℕ):ℂ:=∫G,bare4 data p m G ∂haar4
def signedIntegral(p:Face→ℝ)(m:ℕ)(W:Bool→GroupWindow)(i:LiftIndex):ℂ:=∫G,(signedWindow W i G:ℂ)*bare4 data p m G ∂haar4
theorem off_chart_flat{U:Set (Fin 4→Frame)}(uo:IsOpen U)(sub:reggeFrames⊆U)(p:Face→ℝ)(k:ℕ):
    Tendsto (fun m:ℕ=>(m:ℝ)^k*(∫G in Uᶜ,‖bare4 data p m G‖ ∂haar4)) atTop (𝓝 0):=by
  have L:=(off_regge_flat U uo sub p k).const_mul ((haarNorm^4).toReal)
  rw [mul_zero] at L
  apply L.congr';filter_upwards with m
  rw [normalized_four,Measure.restrict_smul,integral_smul_measure,smul_eq_mul];ring
theorem weighted_split(p:Face→ℝ)(W:Bool→GroupWindow)(wm:∀o,Measurable (W o))(wr:∀o G,0≤W o G ∧ W o G≤1)
    {U:Set (Fin 4→Frame)}(uo:IsOpen U)(sub:reggeFrames⊆U)(one:∀G∈U,weightSum W G=1)(k:ℕ):
    Tendsto (fun m:ℕ=>(m:ℂ)^k*(rawVertex p m-∑i:LiftIndex,signedIntegral p m W i)) atTop (𝓝 0):=by
  classical
  have D(m:ℕ):Integrable (bare4 data p m) haar4:=(env_haar4 data).mono' (bare_measurable data p m).aestronglyMeasurable (ae_of_all _ (bare_bound data p m))
  have sw(i:LiftIndex)(G:Fin 4→Frame):‖(signedWindow W i G:ℂ)‖ ≤ 1:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ signedWindow W i G from (wr i.1 _).1)];exact (wr i.1 _).2
  have im(i:LiftIndex)(m:ℕ):Integrable (fun G=>(signedWindow W i G:ℂ)*bare4 data p m G) haar4:=
    test_integrable (env_haar4 data) (Complex.continuous_ofReal.measurable.comp ((wm i.1).comp (lift_cont i.2).measurable)) (bare_measurable data p m) (sw i) (bare_bound data p m)
  let K:ℝ:=1+Fintype.card LiftIndex
  have K0:0≤K:=by dsimp only [K];positivity
  have wb(G:Fin 4→Frame):‖1-(weightSum W G:ℂ)‖≤K:=by
    rw [weightSum,Complex.ofReal_sum]
    calc _≤‖(1:ℂ)‖+‖∑i:LiftIndex,(signedWindow W i G:ℂ)‖:=norm_sub_le .. 
         _≤1+∑_:LiftIndex,(1:ℝ):=by rw [norm_one];gcongr;exact (norm_sum_le _ _).trans (sum_le_sum (fun i _=>sw i G))
         _=K:=by simp [K]
  have equal(m:ℕ):rawVertex p m-∑i:LiftIndex,signedIntegral p m W i=
        ∫G in Uᶜ,(1-(weightSum W G:ℂ))*bare4 data p m G ∂haar4:=by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun G nG=>by simp [one G (by simpa using nG)])]
    unfold rawVertex signedIntegral
    rw [←integral_finsetSum (f:=fun i G=>(signedWindow W i G:ℂ)*bare4 data p m G) univ (fun i _=>im i m)]
    rw [←integral_sub (D m) (integrable_finsetSum _ (fun i _=>im i m))]
    apply integral_congr_ae;apply ae_of_all;intro G
    simp only [weightSum,Complex.ofReal_sum,←sum_mul,sub_mul,one_mul]
  have bound(m:ℕ):‖rawVertex p m-∑i:LiftIndex,signedIntegral p m W i‖≤K*(∫G in Uᶜ,‖bare4 data p m G‖ ∂haar4):=by
    rw [equal,←integral_const_mul]
    apply norm_integral_le_of_norm_le ((D m).norm.integrableOn.const_mul _);apply ae_of_all;intro G
    rw [norm_mul];exact mul_le_mul_of_nonneg_right (wb G) (norm_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have t:=(off_chart_flat uo sub p k).const_mul K;rw [mul_zero] at t
  refine squeeze_zero (fun _=>norm_nonneg _) ?_ t;intro m;rw [norm_mul,norm_pow,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (bound m) (by positivity)).trans_eq (by ring)
#print axioms weighted_split
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
