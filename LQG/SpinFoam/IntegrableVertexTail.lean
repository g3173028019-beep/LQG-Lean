import LQG.SpinFoam.CompleteAngularPropagatorDecay
import LQG.SpinFoam.ExteriorOscillatoryGap

/-! The true four-Lorentz-frame Haar exterior for the complete CP¹
angular integrals. The choice of one nonmatching face depends on the
external frames only and is made *after* integrating its projective
coordinate. No derivative of a switched face or of a group cutoff is
taken. The stripped tail is O(m^{-k}) for every k, not merely o(1). -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Matrix Finset KernelIBP Set GroupHessian LightlikePort Benchmark
open scoped BigOperators
noncomputable section
def bare4(D:VertexDatum)(p:Face→ℝ)(m:ℕ)(G:Fin 4→Frame):ℂ:=
  ∏e:Face,propag (D.twoSpin e) m (p e) (first G e.1.1) (first G e.1.2) (D.front e) (D.back e)
def exterior(B:ℝ):Set (Fin 4→Frame):={G|∃i:Fin 4,B ≤ ‖entries (G i)‖}
def labelData(D:VertexDatum):Boundary:=⟨D.twoSpin,D.front,D.back,D.unitFront,D.unitBack⟩
theorem all_envelope(n m:ℕ)(p:ℝ)(X Y:Frame){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1):
    ‖propag n m p X Y ξ η‖ ≤ mass2 X Y:=norm_integral_le_of_norm_le (frame_pair_integrable X Y)
      (ae_of_all _ (full_chart_envelope n m p X Y ux uy))
theorem bare_bound(D:VertexDatum)(p:Face→ℝ)(m:ℕ)(G:Fin 4→Frame):‖bare4 D p m G‖ ≤ firstEnvelope G:=by
  rw [bare4,norm_prod];exact prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun e _=>all_envelope _ _ _ _ _ (D.unitFront e) (D.unitBack e))
theorem bare_measurable(D:VertexDatum)(p:Face→ℝ)(m:ℕ):Measurable (bare4 D p m):=by
  apply Finset.measurable_prod univ;intro e _
  have el(a:Tet)(i j:Fin 2):Measurable (fun t:(Fin 4→Frame) × ℂ=>(first t.1 a).val i j):=by
    simp only [first,fixLast_eq_gauge]
    have hc:Continuous (fun g:Frame=>g.val i j):=(show Continuous (fun g:Frame=>g.val) from continuous_subtypeVal).matrix_elem i j
    exact hc.measurable.comp ((measurable_gauge_apply _).comp measurable_fst)
  have h:Measurable (fun t:(Fin 4→Frame) × ℂ=>integrand (D.twoSpin e) m (p e) (first t.1 e.1.1) (first t.1 e.1.2) (D.front e) (D.back e) (chart t.2)):=by
    unfold integrand field faceK invFaceDensity coherentKernel angular transport sizeSq chart herm antipode
    dsimp only [Prod.fst,Prod.snd];fun_prop (disch:=assumption)
  exact h.stronglyMeasurable.integral_prod_right'.measurable
theorem bare_integrable(D:VertexDatum)(p:Face→ℝ)(m:ℕ):Integrable (bare4 D p m) gaugeHaar:=
  (first_integrable (labelData D)).mono' (bare_measurable D p m).aestronglyMeasurable (ae_of_all _ (bare_bound D p m))
theorem selected_product {ι:Type*}[Fintype ι][DecidableEq ι](a b:ι→ℝ)(m C:ℝ)(e:ι)
    (ap:∀i,0 ≤ a i)(bp:∀i,0 ≤ b i)(all:∀i,a i ≤ b i)(one:m*a e ≤ C*b e)(cp:0 ≤ C):
    m*∏i,a i ≤  C*∏i,b i:=by
  rw [←mul_prod_erase univ a (mem_univ e),←mul_prod_erase univ b (mem_univ e),←mul_assoc,←mul_assoc]
  exact mul_le_mul one (prod_le_prod₀ (fun i _=>ap i) (fun i _=>all i)) (prod_nonneg (fun i _=>ap i)) (mul_nonneg cp (bp e))
theorem uniform_Haar_tail(D:VertexDatum)(p:Face→ℝ)(positive:∀e,0<D.twoSpin e)(sat:∀e,faceRatio D e=1)
    (ang:spinorCritical D)(cov:RapidityCover D.frame):
    ∃B:ℝ,0<B ∧ ∀k:ℕ,∃C:ℝ,0 ≤ C ∧ ∀m:ℕ,((m+1:ℕ):ℝ)^k*(∫G in exterior B,‖bare4 D p (m+1) G‖ ∂gaugeHaar)  ≤  C:=by
  classical
  obtain ⟨ε,B,ep,bp,select⟩:=select_exterior D sat ang cov
  refine ⟨B,bp,?_⟩;intro k
  have single(e:Face):∃C:ℝ,0 ≤ C ∧ ∀X Y:Frame,ε ≤ columnMis X Y (D.front e) (antipode (D.back e))→∀m:ℕ,
      ((m+1:ℕ):ℝ)^k*‖propag (D.twoSpin e) (m+1) (p e) X Y (D.front e) (D.back e)‖ ≤ C*mass2 X Y:=by
    have h:=face_decay k (D.twoSpin e-1) (p e) (D.unitFront e) (D.unitBack e) ep
    simpa only [Nat.sub_add_cancel (positive e)] using h
  choose C cp hc using single
  let total:=∑e:Face,C e
  have tp:0 ≤ total:=sum_nonneg (fun e _=>cp e)
  have cn(e:Face):C e ≤ total:=single_le_sum (fun i _=>cp i) (mem_univ e)
  have dom(m:ℕ)(G:Fin 4→Frame)(out:G∈exterior B):
      ((m+1:ℕ):ℝ)^k*‖bare4 D p (m+1) G‖ ≤ total*firstEnvelope G:=by
    obtain ⟨e,mis⟩:=select (first G) (fun _=>chart 0) (first0 G) (by rcases out with ⟨i,hi⟩;exact ⟨i,by rwa [firstFree]⟩)
    have pos(f:Face):0 ≤ mass2 (first G f.1.1) (first G f.1.2):=(mass_pos ..).le
    have h:=hc e (first G e.1.1) (first G e.1.2) mis.le m
    rw [bare4,norm_prod];apply selected_product _ _ _ total e (fun _=>norm_nonneg _) pos
    · intro i;exact all_envelope _ _ _ _ _ (D.unitFront i) (D.unitBack i)
    · exact h.trans (mul_le_mul_of_nonneg_right (cn e) (pos e))
    · exact tp
  let totalI:=∫G, total*firstEnvelope G ∂gaugeHaar
  have fp(G:Fin 4→Frame):0 ≤ firstEnvelope G:=prod_nonneg (fun e _=>(mass_pos ..).le)
  have ie:= (first_integrable (labelData D)).const_mul total
  refine ⟨totalI,integral_nonneg (fun G=>mul_nonneg tp (fp G)),?_⟩
  have closed:IsClosed (exterior B):=by
    have co(i:Fin 4):Continuous (fun G:Fin 4→Frame=>entries (G i)):=((show Continuous (fun g:Frame=>g.val) from continuous_subtypeVal).comp (continuous_apply i))
    unfold exterior
    simp only [setOf_exists];exact isClosed_iUnion_of_finite (fun i=>isClosed_le continuous_const (co i).norm)
  intro m;rw [←integral_const_mul]
  calc _  ≤  ∫G in exterior B,total*firstEnvelope G ∂gaugeHaar:=
         setIntegral_mono_on (((bare_integrable D p (m+1)).norm.const_mul _).integrableOn) ie.integrableOn closed.measurableSet (dom m)
       _  ≤  totalI:=setIntegral_le_integral ie (ae_of_all _ fun G=>mul_nonneg tp (fp G))
theorem benchmark_Haar_tail(p:Face→ℝ):∃B:ℝ,0<B ∧ ∀k:ℕ,∃C:ℝ,0 ≤ C ∧ ∀m:ℕ,
    ((m+1:ℕ):ℝ)^k*(∫G in exterior B,‖bare4 data p (m+1) G‖ ∂gaugeHaar) ≤ C:=
  uniform_Haar_tail data p benchmark_positive (fun e=>(Benchmark.wedge e).saturates) (fun e=>(Benchmark.wedge e).critical) benchmark_cover
#print axioms bare_integrable
#print axioms benchmark_Haar_tail
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
