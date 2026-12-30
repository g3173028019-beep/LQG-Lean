import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! A compact product may have uncountably many coordinates. Its
entire Borel sigma algebra need not be the cylinder sigma algebra.
Real-valued continuous tests are nevertheless uniformly approximable
by genuinely finite-coordinate tests. No a.e. intersection. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace LQG.Kinematics.RadIndex
variable {I K:Type*}[TopologicalSpace K][T2Space K][CompactSpace K]
def raw (I K:Type*):=I→K
theorem actual_finite_control (f:C(I→K,ℝ))(eps:ℝ)(positive:0<eps):
 ∃J:Finset I,∀a b:I→K,(∀i∈J,a i=b i)→dist (f a) (f b)<eps:=by
 classical
 let bad:Set ((I→K)×(I→K)) := {p | eps≤dist (f p.1) (f p.2)}
 have closed:IsClosed bad:=isClosed_le continuous_const
   ((f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd))
 let U:I→Set ((I→K)×(I→K)):=fun i=>{p | p.1 i≠p.2 i}
 have op (i:I):IsOpen (U i):=isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
     ((continuous_apply i).comp continuous_snd)
 have cover:bad⊆⋃i,U i:=by
   rintro ⟨a,b⟩ hb
   have ne:a≠b:=by intro eq;subst b;change eps≤dist (f a) (f a) at hb;simp_all
   by_contra no
   apply ne;funext i
   by_contra diff;exact no (Set.mem_iUnion.mpr ⟨i,diff⟩)
 obtain ⟨J,small⟩:=closed.isCompact.elim_finite_subcover U op cover
 refine ⟨J,?_⟩;intro a b eq
 by_contra! h
 have hit:=small (show (a,b)∈bad from h)
 obtain ⟨i,hi⟩:=Set.mem_iUnion.mp hit
 obtain ⟨inside,different⟩:=Set.mem_iUnion.mp hi
 exact different (eq i inside)
def fill [DecidableEq I](J:Finset I)(base:I→K)(a:J→K):I→K:=
 fun i=>if h:i∈J then a ⟨i,h⟩ else base i
theorem fill_continuous [DecidableEq I](J:Finset I)(base:I→K):Continuous (fill J base):=by
 apply continuous_pi;intro i
 by_cases h:i∈J
 · simpa [fill,h] using (continuous_apply (⟨i,h⟩:J):Continuous (fun x:J→K=>x ⟨i,h⟩))
 · simp [fill,h]
variable [MeasurableSpace K][BorelSpace K][SecondCountableTopology K]
theorem observed_measurable {Ω:Type*}[MeasurableSpace Ω](a:Ω→I→K)
 (meas:∀i,Measurable (fun x=>a x i))(base:I→K)(f:C(I→K,ℝ)):
 Measurable (fun ω=>f (a ω)):=by
 classical
 choose J hJ using fun n:ℕ=>actual_finite_control f (1/((n:ℝ)+1)) (by positivity)
 let test:=fun (n:Nat)(ω:Ω)=>f (fill (J n) base (fun i=>a ω i))
 have hM (n:Nat):Measurable (test n):=
   (f.continuous.comp (fill_continuous (J n) base)).measurable.comp
     (Measurable.of_eval (fun i=>meas i))
 refine measurable_of_tendsto_metrizable hM (tendsto_pi_nhds.mpr ?_)
 intro ω;apply Metric.tendsto_atTop.mpr;intro eps pos
 have tend:Tendsto (fun n:Nat=>1/((n:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 obtain ⟨n,hn⟩:=eventually_atTop.1 (tend.eventually (gt_mem_nhds pos))
 refine ⟨n,fun j hj=>lt_trans (hJ j _ _ ?_) (hn j hj)⟩
 intro i inside;simp [fill,inside]
end LQG.Kinematics.RadIndex
