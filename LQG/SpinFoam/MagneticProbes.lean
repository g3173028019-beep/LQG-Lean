import LQG.SpinFoam.CoherentEdgeResolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Every magnetic coefficient at arbitrary four spins can be recovered by
a finite combination of actual normalized coherent measurements. Consequently
coordinatewise convergent vertex integrals stay in this finite spin space,
without assuming a new singular coefficient integral or exchanging limits. -/
namespace LQG.SpinFoam.Edge
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def unitMag (s : Spins) (p : Ix s) : Ix s→ℂ := fun q => if q=p then 1 else 0

theorem finite_probes (s : Spins) (p : Ix s) :
    ∃ b : Directions→₀ℂ,∀ q,∑ u∈b.support,b u * coherentBasis s u q=unitMag s p q := by
  classical
  let S := Submodule.span ℂ (Set.range (coherentBasis s))
  let W (u : Directions) := (weights s * conj (coherentBasis s u p)) • coherentBasis s u
  have cW : Continuous W :=
    (continuous_const.mul (Complex.continuous_conj.comp (basis_cont s p))).smul (continuous_pi (basis_cont s))
  have iW : Integrable W Ω := cW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mem : (∫ u,W u ∂Ω)∈S := by
    apply (S.restrictScalars ℝ).convex.integral_mem S.closed_of_finiteDimensional _ iW
    exact Filter.Eventually.of_forall fun u => S.smul_mem _ (Submodule.subset_span (Set.mem_range_self u))
  have id : (∫ u,W u ∂Ω)=unitMag s p := by
    funext q
    have h := congrArg (fun A : Operators s => A q p) (raw_resolution s)
    change weights s*(∫ u,coherentBasis s u q*star (coherentBasis s u p) ∂Ω)=(1:Operators s) q p at h
    let Q : (Ix s→ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj q
    change Q (∫ u,W u ∂Ω)=_
    rw [←Q.integral_comp_comm iW]
    change (∫ u,(weights s*conj (coherentBasis s u p))*coherentBasis s u q ∂Ω)=_
    have w (u : Directions) : (weights s*conj (coherentBasis s u p))*coherentBasis s u q=
      weights s*(coherentBasis s u q*star (coherentBasis s u p)) := by rw [Complex.star_def];ring
    simp_rw [w]
    rw [integral_const_mul,h]
    simp [unitMag,Matrix.one_apply]
  rw [id] at mem
  change unitMag s p ∈ Submodule.span ℂ (Set.range (coherentBasis s)) at mem
  rw [←Finsupp.range_linearCombination] at mem
  obtain ⟨b,hb⟩ := mem
  refine ⟨b,fun q => ?_⟩
  have h := congrFun hb q
  simpa [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,smul_eq_mul] using h

def hasMagnetic (s : Spins) (F : Directions→ℂ) := ∃ a:Ix s→ℂ,∀ u,F u=∑ p,a p*coherentBasis s u p

theorem eval_probes {s : Spins} (p : Ix s) (b : Directions→₀ℂ)
    (hb : ∀ q,∑ u∈b.support,b u*coherentBasis s u q=unitMag s p q) (a : Ix s→ℂ) :
    (∑ u∈b.support,b u*(∑ q,a q*coherentBasis s u q))=a p := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (q : Ix s) : (∑ u∈b.support,b u*(a q*coherentBasis s u q))=a q*unitMag s p q := by
    rw [←hb,Finset.mul_sum];apply Finset.sum_congr rfl;intro u _;ring
  simp_rw [h];simp [unitMag,mul_ite]

theorem magnetic_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (s : Spins) (f : X→Directions→ℂ)
    (h : ∀ x,hasMagnetic s (f x)) (hi : ∀ u,Integrable (fun x => f x u) μ) :
    hasMagnetic s (fun u => ∫ x,f x u ∂μ) := by
  classical
  choose b hb using finite_probes s
  let C (p : Ix s) (x : X) := ∑ u∈(b p).support,(b p) u*f x u
  have hc (p : Ix s) : Integrable (C p) μ :=
    integrable_finsetSum _ (fun u _ => (hi u).const_mul _)
  have ev (u : Directions) (x : X) : f x u=∑ p,C p x*coherentBasis s u p := by
    obtain ⟨a,ha⟩ := h x
    have hx (p : Ix s) : C p x=a p := by simp_rw [C,ha];exact eval_probes p (b p) (hb p) a
    simp only [hx];exact ha u
  refine ⟨fun p => ∫ x,C p x ∂μ, fun u => ?_⟩
  simp_rw [ev u,integral_finsetSum (f:=fun p x => C p x*coherentBasis s u p) _ (fun p _ => (hc p).mul_const _),integral_mul_const]

#print axioms finite_probes
#print axioms magnetic_integral
end
end LQG.SpinFoam.Edge
