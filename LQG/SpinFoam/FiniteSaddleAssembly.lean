import LQG.SpinFoam.ReggePatchPartition
/-! Measure-theoretic gluing principle for arbitrary finite resolved
critical configurations. The local packet at each point can be chosen
independently; repeated lift coefficients are counted only when the
underlying group points are injectively labeled. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Metric Set Filter Function MeasureTheory Finset
open scoped Topology
noncomputable section
variable {X ι:Type*}[TopologicalSpace X][T2Space X][Fintype ι]
theorem choose_disjoint{z:ι→X}(inj:Injective z):
    ∃V:ι→Set X,(∀i,z i∈V i ∧ IsOpen (V i)) ∧ Pairwise (fun i j=>Disjoint (V i) (V j)):=by
  obtain ⟨Ω,h,p⟩:=(finite_range z).t2_separation
  exact ⟨fun i=>Ω (z i),fun i=>h _,fun i j ne=>p (mem_range_self i) (mem_range_self j) (fun e=>ne (inj e))⟩
theorem locally_one{z:ι→X}{V:ι→Set X}(nbr:∀i,z i∈V i ∧ IsOpen (V i))(sep:Pairwise fun i j=>Disjoint (V i) (V j))
    {W:ι→X→ℝ}(sub:∀i,support (W i)⊆V i)(plateau:∀i,W i=ᶠ[𝓝 (z i)] 1):
    ∃U:Set X,IsOpen U ∧ range z⊆U ∧ ∀G∈U, ∑i,W i G=1:=by
  classical
  let A: Set X:={G|∑i,W i G=1}
  refine ⟨interior A,isOpen_interior,?_,fun _ h=>interior_subset h⟩
  rintro _ ⟨i,rfl⟩;apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(nbr i).2.mem_nhds (nbr i).1,plateau i] with G near u
  change ∑j,W j G=1;rw [sum_eq_single i];exact u
  · intro j _ ji;exact notMem_support.mp (fun h=>Set.disjoint_left.mp (sep ji) (sub j h) near)
  · simp
variable [MeasurableSpace X] {μ:Measure X}
theorem join_remainder{U:Set X}{f:ℕ→X→ℂ}(im:∀m,Integrable (f m) μ){W:ι→X→ℝ}(wm:∀i,Measurable (W i))
    (wr:∀i G,0≤W i G ∧ W i G≤1)(unit:∀G∈U,∑i,W i G=1)(k:ℕ)
    (flat:Tendsto (fun m:ℕ=>(m:ℝ)^k*(∫G in Uᶜ,‖f m G‖ ∂μ)) atTop (𝓝 0)):
    Tendsto (fun m:ℕ=>(m:ℂ)^k*((∫G,f m G ∂μ)-∑i,∫G,(W i G:ℂ)*f m G ∂μ)) atTop (𝓝 0):=by
  classical
  let Wsum:=fun G=>∑i:ι,W i G
  have sw(i:ι)(G:X):‖(W i G:ℂ)‖≤1:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wr i G).1];exact (wr i G).2
  have weights(i:ι)(m:ℕ):Integrable (fun G=>(W i G:ℂ)*f m G) μ:=by
    apply (im m).mono;exact (Complex.continuous_ofReal.measurable.comp (wm i)).aestronglyMeasurable.mul (im _).aestronglyMeasurable
    apply ae_of_all;intro G;rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (sw i G)
  let K:ℝ:=1+Fintype.card ι
  have wb(G:X):‖1-(Wsum G:ℂ)‖≤K:=by
    rw [show (Wsum G:ℂ)=∑i,(W i G:ℂ) from Complex.ofReal_sum ..]
    calc _≤‖(1:ℂ)‖+‖∑i:ι,(W i G:ℂ)‖:=norm_sub_le ..
         _≤1+∑_:ι,(1:ℝ):=by rw [norm_one];gcongr;exact (norm_sum_le _ _).trans (sum_le_sum (fun i _=>sw i G))
         _=K:=by simp [K]
  have H(m:ℕ):(∫G,f m G ∂μ)-∑i,∫G,(W i G:ℂ)*f m G ∂μ=∫G in Uᶜ,(1-(Wsum G:ℂ))*f m G ∂μ:=by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun G out=>by simp [Wsum,unit G (by simpa using out)])]
    rw [←integral_finsetSum _ (fun i _=>weights i m),←integral_sub (im m) (integrable_finsetSum _ (fun i _=>weights i m))]
    apply integral_congr_ae;apply ae_of_all;intro G;simp only [Wsum,Complex.ofReal_sum,←sum_mul,sub_mul,one_mul]
  have bound(m:ℕ):‖(∫G,f m G ∂μ)-∑i,∫G,(W i G:ℂ)*f m G ∂μ‖≤K*(∫G in Uᶜ,‖f m G‖ ∂μ):=by
    rw [H,←integral_const_mul];apply norm_integral_le_of_norm_le ((im m).norm.integrableOn.const_mul K);apply ae_of_all;intro G
    rw [norm_mul];exact mul_le_mul_of_nonneg_right (wb G) (norm_nonneg _)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have L:=flat.const_mul K;rw [mul_zero] at L
  refine squeeze_zero (fun _=>norm_nonneg _) ?_ L
  intro m;rw [norm_mul,norm_pow,Complex.norm_natCast];exact (mul_le_mul_of_nonneg_left (bound m) (by positivity)).trans_eq (by ring)
#print axioms locally_one
#print axioms join_remainder
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
