import LQG.Continuum.HanFiniteGramFeatures
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
/-! Why the noncompact transfer integrals may be formed despite the
sign problem: the absolutely integrable two-layer *positive-definite
kernel*, not the pointwise sign, forces every component of a finite
Gram realization to be L¹. No infinite-rank or formal Fubini claim. -/
noncomputable section
open MeasureTheory Complex Finset
open scoped ComplexConjugate InnerProductSpace
namespace LQG.Continuum.HanReflect
variable {X E:Type*}[MeasurableSpace X][NormedAddCommGroup E][InnerProductSpace ℂ E]
def probeDomain (μ:Measure X)(u:X→E):Submodule ℂ E where
  carrier:={e:E | Integrable (fun x=>inner ℂ e (u x)) μ}
  zero_mem':=by simp
  add_mem':=by intro a b ha hb
               change Integrable (fun x=>inner ℂ (a+b) (u x)) μ
               have q:(fun x=>inner ℂ (a+b) (u x))=(fun x=>inner ℂ a (u x))+(fun x=>inner ℂ b (u x)):=by funext x;exact inner_add_left .. 
               rw [q];exact ha.add hb
  smul_mem':=by intro c e he;change Integrable (fun x=>inner ℂ (c • e) (u x)) μ;simpa only [inner_smul_left] using he.const_mul (conj c)
theorem all_probes_integrable [FiniteDimensional ℂ E] {μ:Measure X}[SFinite μ](u:X→E)
 (h:Integrable (fun z:X×X=>inner ℂ (u z.2) (u z.1)) (μ.prod μ))(e:E):
 Integrable (fun x=>inner ℂ e (u x)) μ:=by
  let V:=probeDomain μ u
  have good:∀ᵐ x ∂μ,u x∈V:=h.prod_left_ae
  have reduced:Integrable (fun x=>inner ℂ (V.starProjection e) (u x)) μ:=V.starProjection_apply_mem e
  refine reduced.congr ?_
  filter_upwards [good] with x hx
  have z:inner ℂ (e-V.starProjection e) (u x)=0:=(V.mem_orthogonal' _).mp (V.sub_starProjection_mem_orthogonal e) _ hx
  exact (sub_eq_zero.mp ((inner_sub_left ..).symm.trans z)).symm
theorem finite_features_L1 {I:Type*}[Fintype I][DecidableEq I]{μ:Measure X}[SFinite μ](v:I→X→ℂ)
 (h:Integrable (fun z:X×X=>∑i,v i z.1*conj (v i z.2)) (μ.prod μ))(i:I):Integrable (v i) μ:=by
  let u:X→EuclideanSpace ℂ I:=fun x=>WithLp.toLp 2 (fun j=>v j x)
  have eq:(fun z:X×X=>inner ℂ (u z.2) (u z.1))=(fun z=>∑i,v i z.1*conj (v i z.2)):=by funext z;simp [PiLp.inner_apply,u,RCLike.inner_apply]
  have q:=all_probes_integrable u (eq ▸ h) (EuclideanSpace.single i 1)
  simpa only [EuclideanSpace.inner_single_left,map_one,mul_one,one_mul,u,WithLp.ofLp_toLp] using q
#print axioms all_probes_integrable
#print axioms finite_features_L1
end LQG.Continuum.HanReflect
