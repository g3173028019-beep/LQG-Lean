import LQG.Kinematics.AnalyticMeshRealShrinkingWilsonLaw
import LQG.Continuum.MatrixWeyl
import Mathlib.MeasureTheory.Measure.OpenPos
/-! The AL vacuum does not live on smooth connections: genuine shrinking
closed Wilson probes visit all conjugacy classes repeatedly. The
separating event is countably generated and gauge invariant. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Tiny
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Continuum.MatrixClass
def radius (n:ℕ):ℝ:=(1/2:ℝ)^n
theorem radius_pos (n:ℕ):0<radius n:=pow_pos (by norm_num) n
theorem radius_inj:Function.Injective radius:=(pow_right_strictAnti₀ (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)).injective
theorem shrinking:Tendsto radius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
def U (n:ℕ): (Arc Three→SU2)→SU2:=loop (radius n) (radius_pos n)
def W (n:ℕ)(A:Arc Three→SU2):ℝ:=su2HalfTr (U n A)
theorem at_law (n:ℕ):MeasurePreserving (U n) law H:=marginal radius radius_pos radius_inj n
theorem opening (O:Set SU2)(ho:IsOpen O)(non:O.Nonempty):∀ᵐ A ∂law,∃ᶠ n in atTop,U n A∈O:=by
 let hit:=fun n=>U n ⁻¹' O
 have m:∀n,MeasurableSet (hit n):=fun n=>ho.measurableSet.preimage (at_law n).measurable
 have ind:iIndepSet hit law:=(iIndepSet_iff_meas_biInter m).2 fun S=>
   (independent radius radius_pos radius_inj).measure_inter_preimage_eq_mul S (fun _ _=>ho.measurableSet)
 have q:∀n,law (hit n)=H O:=fun n=>(at_law n).measure_preimage ho.measurableSet.nullMeasurableSet
 have qpos:H O≠0:=(ho.measure_pos H non).ne'
 have all:law (limsup hit atTop)=1:=measure_limsup_eq_one m ind (by simp_rw [q];exact ENNReal.tsum_const_eq_top_of_ne_zero qpos)
 exact ((mem_ae_iff_prob_eq_one (measurableSet_limsup m)).2 all).mono (fun _ h=>mem_limsup_iff_frequently_mem.mp h)
theorem recurrent:∀ᵐ A ∂law,∀O:Set SU2,IsOpen O→O.Nonempty→∃ᶠ n in atTop,U n A∈O:=by
 let b:=countableBasis SU2
 have many:∀ᵐ A ∂law,∀i:b,∃ᶠ n in atTop,U n A∈i.val:=ae_all_iff.mpr (fun i=>opening _ (isOpen_of_mem_countableBasis i.property)
     (Set.nonempty_iff_ne_empty.mpr (fun e=>empty_notMem_countableBasis SU2 (e ▸ i.property))))
 filter_upwards [many] with A good;intro O op non
 obtain ⟨a,ax⟩:=non;obtain ⟨B,ib,_,sub⟩:=(isBasis_countableBasis SU2).exists_subset_of_mem_open ax op
 exact (good ⟨B,ib⟩).mono (fun _ h=>sub h)
theorem all_trace_classes:∀ᵐ A ∂law,∀w∈Set.Icc (-1:ℝ) 1,∀ε>0,∃ᶠ n in atTop,|W n A-w|<ε:=by
 filter_upwards [recurrent] with A rec;intro w hw ε ep
 let O: Set SU2:={q| |su2HalfTr q-w|<ε}
 have m:IsOpen O:=isOpen_lt ((continuous_su2HalfTr.sub continuous_const).abs) continuous_const
 have non:O.Nonempty:=⟨torusExp (Real.arccos w),by change |su2HalfTr (torusExp _) -w|<ε;rw [su2HalfTr_torusExp,Real.cos_arccos hw.1 hw.2];simpa using ep⟩
 exact rec O m non
def classicalAtVertex (A:Arc Three→SU2):Prop:=Tendsto (fun n=>W n A) atTop (𝓝 1)
def negEvent:Set (Arc Three→SU2):=limsup (fun n=>{A|W n A<0}) atTop
theorem neg_meas:MeasurableSet negEvent:=measurableSet_limsup (fun n=>measurableSet_lt (continuous_su2HalfTr.measurable.comp (at_law n).measurable) measurable_const)
theorem full_negative:law negEvent=1:=by
 apply (mem_ae_iff_prob_eq_one neg_meas).1
 filter_upwards [all_trace_classes] with A good
 apply mem_limsup_iff_frequently_mem.mpr
 exact (good (-1) (by norm_num) 1 zero_lt_one).mono fun _ hz=>by
   change W _ _<0;have b:W _ _ - (-1)<1:=(abs_lt.mp hz).2;linarith
theorem regular_avoids (A:Arc Three→SU2)(reg:classicalAtVertex A):A∉negEvent:=by
 intro bad
 have often:=mem_limsup_iff_frequently_mem.mp bad
 have pos:∀ᶠ n in atTop,0<W n A:=reg.eventually (lt_mem_nhds zero_lt_one)
 exact (often.and_eventually pos).exists.elim (fun _ p=>(lt_asymm p.1 p.2))
theorem singular (ν:Measure (Arc Three→SU2))(reg:∀ᵐ A ∂ν,classicalAtVertex A):law ⟂ₘ ν:=by
 rw [Measure.MutuallySingular]
 refine ⟨negEventᶜ,neg_meas.compl,?_,?_⟩
 · rw [measure_compl neg_meas (measure_ne_top _ _),full_negative,measure_univ,tsub_self]
 · rw [compl_compl];apply ae_iff.mp
   exact reg.mono regular_avoids
#print axioms all_trace_classes
#print axioms singular
end LQG.Kinematics.Graph.ManifoldAL.Tiny
