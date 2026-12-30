import LQG.Canonical.ChangingSpinPhysicalLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory Filter Set Finset
open scoped Topology InnerProductSpace
theorem depth_shifted(g c:ℝ)(n:ℕ):(∫t,(t-c)^2 ∂(depthLaw g n:Measure ℝ))=(d g-c)^2+1/8:=by
  let s:=depthCut n;have h:[]∈s:=(cut_depth [] n).mpr (by simp)
  let e:=bare s h;let v:=restricted g s e-(c:ℂ) •e
  have pc:sectionH g s (ket [])=column g []:=by
    have p:([true]:Word)∈s:=(cut_depth _ _).mpr (by simp)
    have m:([false]:Word)∈s:=(cut_depth _ _).mpr (by simp)
    change wordCut s (precut g s (ket []))=_;rw [precut_kept g s [] h,column,parent];simp only [map_add,map_smul,map_zero,cut_kept s [] h,cut_kept s [true] p,cut_kept s [false] m]
  have row(i:Dim s):inner (E:=wordSpace s) ℂ (eigen g s i) v=((levels g s i-c:ℝ):ℂ)*inner (E:=wordSpace s) ℂ (eigen g s i) e:=by
    have lin:inner (E:=wordSpace s) ℂ (eigen g s i) ((c:ℂ) •e)=(c:ℂ)*inner (E:=wordSpace s) ℂ (eigen g s i) e:=inner_smul_right (𝕜:=ℂ) (eigen g s i) e (c:ℂ)
    dsimp only [v];rw [inner_sub_right,diagonal,lin,Complex.ofReal_sub];ring
  trans ‖v‖^2
  · change (∫t,(t-c)^2 ∂FiniteBorn.law (eigen g s) (levels g s) e)=_
    rw [FiniteBorn.observations,←(eigen g s).sum_sq_norm_inner_right v];apply Finset.sum_congr rfl;intro i _
    simp only [FiniteBorn.weight,row,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm]
  · change ‖sectionH g s (ket [])-(c:ℂ) •ket []‖^2=_;rw [pc];exact actual_width g c
theorem depth_negative(g:ℝ){c:ℝ}(hc:0<c)(n:ℕ):(depthLaw g n:Measure ℝ).real (Iic 0)*c^2≤(d g-c)^2+1/8:=by
  let μ:Measure ℝ:=depthLaw g n
  have hi:Integrable (fun t:ℝ=>(t-c)^2) μ:=FiniteBorn.law_integrable (eigen g (depthCut n)) (levels g (depthCut n)) (bare (depthCut n) ((cut_depth [] n).mpr (by simp))) _
  calc
    _ = ∫ _ in Iic (0:ℝ), c^2 ∂μ:=by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫t in Iic (0:ℝ),(t-c)^2 ∂μ:=setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Iic (fun t ht=>by change t≤0 at ht;nlinarith only [sq_nonneg t,mul_nonpos_of_nonpos_of_nonneg ht hc.le])
    _ ≤ ∫t,(t-c)^2 ∂μ:=setIntegral_le_integral hi (Eventually.of_forall fun _=>sq_nonneg _)
    _ = _:=depth_shifted g c n
theorem bare_positive_fraction(g:ℝ)(hg:0<g):∃μ:ProbabilityMeasure ℝ,Stieltjes g μ ∧ (6*g^2)/(6*g^2+1)≤(μ:Measure ℝ).real (Ioi 0):=by
  obtain ⟨μ,k,hk,hl⟩:=physical_limit_point g
  have st:=depth_cluster_stieltjes g μ hk hl
  refine ⟨μ,st,?_⟩
  have dz:0<d g:=by unfold d;positivity
  let D:=d g;let c:=(D^2+1/8)/D
  have K:0<D^2+1/8:=by positivity
  have hc:0<c:=div_pos K dz
  have fr:(μ:Measure ℝ) (frontier (Iic (0:ℝ)))=0:=measure_mono_null (frontier_Iic_subset _) (bare_ac g μ st (measure_singleton _))
  have lim:=(ENNReal.continuousAt_toReal (measure_ne_top (μ:Measure ℝ) (Iic 0))).tendsto.comp (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hl fr)
  have B:(μ:Measure ℝ).real (Iic 0)*c^2≤(D-c)^2+1/8:=le_of_tendsto (lim.mul_const (c^2)) (Eventually.of_forall fun n=>depth_negative g hc (k n))
  have hD:D≠0:=dz.ne'
  have Q:((D-c)^2+1/8)/c^2=(1/8)/(D^2+1/8):=by dsimp only [c];field_simp [K.ne',hD] <;> ring_nf <;> simp [←mul_pow,mul_inv_cancel₀ hD]
  have N:=(le_div_iff₀ (sq_pos_of_pos hc)).mpr B;rw [Q] at N
  have P:(μ:Measure ℝ).real (Iic 0)+(μ:Measure ℝ).real (Ioi 0)=1:=by simpa using measureReal_add_measureReal_compl (μ:=(μ:Measure ℝ)) (s:=Iic (0:ℝ)) measurableSet_Iic
  have id:D^2/(D^2+1/8)+(1/8)/(D^2+1/8)=1:=by field_simp [K.ne'] <;> ring
  have dr:D^2=3*g^2/4:=by dsimp only [D,d];rw [mul_pow,Real.sq_sqrt (by norm_num :(0:ℝ)≤3/4)];ring
  have ratio:6*g^2/(6*g^2+1)=D^2/(D^2+1/8):=by rw [dr];field_simp <;>ring
  rw [ratio];linarith only [N,P,id]
#print axioms depth_shifted
#print axioms bare_positive_fraction
end
end LQG.Canonical.ChangingSpinTree
