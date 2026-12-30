import LQG.SpinFoam.LocalizedVertexIdentity

/-! Genuine smooth compact test boxes supported in an arbitrarily small
*physical* group neighborhood, with a separately chosen angular plateau.
The coordinates have their true product sup norm; no Euclidean-norm
identification or discontinuous sharp localization is used. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Matrix Metric Set Filter MeasureTheory Finset LightlikePort
open scoped ContDiff Topology
noncomputable section
theorem smooth_plateau{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{r:ℝ}(rp:0<r):
    ∃f:E→ℝ,ContDiff ℝ ∞ f ∧ Function.support f⊆closedBall 0 r ∧ (∀x,0≤f x ∧ f x≤1) ∧ ∀x∈closedBall 0 (r/2),f x=1:=by
  obtain ⟨f,s,rg,supp,one⟩:=exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) (isOpen_ball (x:=(0:E)) (ε:=r)) (isClosed_closedBall (x:=(0:E)) (ε:=r/2)) (closedBall_subset_ball (half_lt_self rp))
  exact ⟨f,s,supp ▸ ball_subset_closedBall,fun x=>rg (mem_range_self x),fun x hx=>(one x).mp hx⟩
theorem order_cont:Continuous orderTriple:=by
  apply continuous_pi;intro i;fin_cases i <;>simp [orderTriple] <;>fun_prop
theorem nodes_cont(S:CriticalConfiguration):Continuous (moveNodes S):=by
  have adj:Continuous adjCoords:=by
    apply continuous_pi;intro i;fin_cases i <;>simp [adj_formula] <;>fun_prop
  have nodeC:Continuous nodeChart:=continuousOn_bruhat.comp_continuous bru_exp_continuous (fun q=>Complex.exp_ne_zero _)
  exact continuous_pi (fun i=>(((nodeC.comp adj).comp (order_cont.comp (continuous_apply i))).mul_const (S.reference i)))
theorem nodes_zero(S:CriticalConfiguration):moveNodes S 0=S.reference:=by
  funext i;change shiftedChart _ (orderTriple 0)=_
  have z:orderTriple 0=0:=by ext j;fin_cases j <;>rfl
  rw [z,chart_self];rfl
theorem strip_open:IsOpen tripleStrip:=by
  exact (isOpen_set_pi finite_univ (fun _ _=>chart_strip_open)).preimage (continuous_pi (fun i=>order_cont.comp (continuous_apply i)))
theorem zero_strip:(0:Fin 4→Triple)∈tripleStrip:=fun _ _=>by
  change -Real.pi<(0:ℂ).im ∧ (0:ℂ).im<Real.pi;simp [Real.pi_pos]
theorem box_smooth{A:(Fin 4→Triple)→ℝ}{b:Face→ℂ→ℝ}(asmooth:ContDiff ℝ ∞ A)(bs:∀e,ContDiff ℝ ∞ (b e)):
    ContDiff ℝ ∞ (jointWindow A b):=by
  refine (Complex.ofRealCLM.contDiff.comp (asmooth.comp contDiff_fst)).mul ?_
  apply contDiff_prod (t:=univ) (f:=fun e (x:LieDomain)=>(b e (x.2 e):ℂ));intro e _; exact Complex.ofRealCLM.contDiff.comp ((bs e).comp ((contDiff_apply ℝ _ e).comp contDiff_snd))
theorem box_tsupport{A:(Fin 4→Triple)→ℝ}{b:Face→ℂ→ℝ}{r:ℝ}(rp:0<r)(a:Function.support A⊆closedBall 0 r)(bnd:∀e,Function.support (b e)⊆closedBall 0 r):
    tsupport (jointWindow A b)⊆closedBall 0 r:=by
  apply closure_minimal _ isClosed_closedBall;intro q h
  have nz:(A q.1:ℂ)*faceWeights b q.2≠0:=h
  have aa:A q.1≠0:=fun z=>nz (by rw [z];simp)
  have be(e:Face):b e (q.2 e)≠0:=by
    intro z;apply nz;rw [faceWeights,prod_eq_zero (mem_univ e) (show (b e (q.2 e):ℂ)=0 by simp [z]),mul_zero]
  change q∈closedBall ((0:Fin 4→Triple),(0:Face→ℂ)) r
  rw [←closedBall_prod_same,closedBall_pi (0:Face→ℂ) rp.le]
  exact ⟨a aa,fun e _=>bnd e (be e)⟩
theorem physical_support(S:CriticalConfiguration){A:(Fin 4→Triple)→ℝ}{O:Set (Fin 4→Frame)}(sub:Function.support A⊆moveNodes S ⁻¹' O):
    Function.support (S.groupWindow A)⊆O:=by
  intro G h
  by_cases ig:G∈S.groupCell
  · have nz:A (S.readAll G)≠0:=by simpa [Function.mem_support,groupWindow,indicator_of_mem ig] using h
    have hG:=sub nz;change moveNodes S (S.readAll G)∈O at hG;rwa [S.return_group ig] at hG
  · exact False.elim (h (by simp [groupWindow,indicator_of_notMem ig]))
theorem window_range(S:CriticalConfiguration){A:(Fin 4→Triple)→ℝ}(h:∀q,0≤A q ∧ A q≤1)(G:Fin 4→Frame):
    0≤S.groupWindow A G ∧ S.groupWindow A G≤1:=by
  by_cases g:G∈S.groupCell
  · simpa only [groupWindow,indicator_of_mem g] using h (S.readAll G)
  · simp [groupWindow,indicator_of_notMem g]
theorem group_plateau(S:CriticalConfiguration){d:ℝ}(dp:0<d){O:Set (Fin 4→Frame)}(o:O∈𝓝 S.reference):
    ∃A:(Fin 4→Triple)→ℝ,ContDiff ℝ ∞ A ∧ (∀q,0≤A q ∧ A q≤1) ∧ A=ᶠ[𝓝 0] 1 ∧
      Function.support A⊆closedBall 0 d ∧ Function.support A⊆tripleStrip ∧ Function.support (S.groupWindow A)⊆O:=by
  have N:moveNodes S ⁻¹' O∈𝓝 0:=S.nodes_cont.continuousAt.preimage_mem_nhds (S.nodes_zero ▸ o)
  have loc:(closedBall (0:Fin 4→Triple) d ∩ tripleStrip) ∩ moveNodes S ⁻¹' O ∈𝓝 0:=Filter.inter_mem (Filter.inter_mem (closedBall_mem_nhds _ dp) (strip_open.mem_nhds zero_strip)) N
  obtain ⟨r,rp,hr⟩:=Metric.nhds_basis_closedBall.mem_iff.mp loc
  obtain ⟨A,s,sub,rg,one⟩:=smooth_plateau (E:=Fin 4→Triple) rp
  refine ⟨A,s,rg,?_,fun _ h=>(hr (sub h)).1.1,fun _ h=>(hr (sub h)).1.2,S.physical_support (fun _ h=>(hr (sub h)).2)⟩
  filter_upwards [closedBall_mem_nhds (x:=(0:Fin 4→Triple)) (half_pos rp)] with q h;exact one q h
#print axioms box_tsupport
#print axioms group_plateau
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
