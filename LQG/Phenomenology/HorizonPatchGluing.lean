import LQG.Phenomenology.HorizonAllSpinBlocks
import Mathlib.Topology.Order.IntermediateValue

/-! # Exact patch tests for rotating-horizon proposals
arXiv:2603.19763v1, §§3, 4.7 and Appendix B propose a latitude-dependent
effective level and an independent narrow-ring approximation. This file
tests two stronger *exact* interpretations: an everywhere continuously
varying *integer* level, and independent vacuum projection of two patches.
It does not test the accuracy of a saddle-point entropy or claim to refute
the approximate rotating proposal. The finite-level gluing theorem assumes
the two patches are in the same SU(2)_k theory, not an unspecified interface
between different levels.
-/
namespace LQG.Phenomenology.Horizon.Patch

open LQG.Phenomenology.Horizon.AllSpin
noncomputable section

/-- The physical output boundary label is left open. -/
def paths (k : ℕ) : List ℕ→ℕ→ℕ→ℕ
  | [], c,b => if c=b then 1 else 0
  | a::as,c,b => ∑j ∈ Finset.range (width k a c+1),paths k as (output a c j) b

theorem vacuum (k : ℕ) (as : List ℕ) (c : ℕ) : paths k as c 0=blocks k as c := by
  induction as generalizing c with
  | nil => rfl
  | cons a as ih => simp only [paths,blocks,ih]

/-- Exact composition includes every boundary charge and not just the
locally invariant subspace. The right patch can contain any valid labels. -/
theorem cut (k : ℕ) (as bs : List ℕ) (c w : ℕ)
    (ha : ∀a∈as,a≤k) (hc : c≤k) :
    paths k (as++bs) c w = ∑b ∈ Finset.range (k+1),paths k as c b*paths k bs b w := by
  induction as generalizing c with
  | nil =>
    simp only [List.nil_append,paths,ite_mul,one_mul,zero_mul]
    simp [show c<k+1 by omega]
  | cons a as ih =>
    have aa : a≤k := ha a (by simp)
    have ha' : ∀s∈as,s≤k := fun s h=>ha s (List.mem_cons_of_mem a h)
    simp only [List.cons_append,paths,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ih _ ha' (output_valid aa hc (by omega))

/-- At k=2, each patch contains two spin-1/2 punctures. The glued
sphere also has a non-vacuum interface charge (spin one), giving exactly
two states rather than the one produced by multiplying vacuum counts. -/
theorem level_two_witness :
    paths 2 [1,1,1,1] 0 0=2 ∧ paths 2 [1,1] 0 0*paths 2 [1,1] 0 0=1 ∧
    paths 2 [1,1] 0 2*paths 2 [1,1] 2 0=1 := by decide

theorem continuous_integer_level {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f : X→ℝ) (hf : Continuous f) (quant : ∀x,∃n : ℕ,f x=n) (x y : X) : f x=f y := by
  suffices hh : ∀u v,f u≤f v by exact le_antisymm (hh x y) (hh y x)
  intro u v
  by_contra! h
  obtain ⟨m,hm⟩:=quant u
  obtain ⟨n,hn⟩:=quant v
  have hnm : n<m := by exact_mod_cast (show (n:ℝ)<m by simpa only [←hn,←hm] using h)
  have hgap : (n:ℝ)+1≤m := by exact_mod_cast hnm
  obtain ⟨w,hw⟩ := intermediate_value_univ v u hf (show (n:ℝ)+1/2∈Set.Icc (f v) (f u) by
    rw [hn,hm];constructor <;>linarith)
  obtain ⟨j,hj⟩:=quant w
  have lo : n<j := by exact_mod_cast (show (n:ℝ)<j by linarith)
  have hi : j<n+1 := by exact_mod_cast (show (j:ℝ)<(n:ℝ)+1 by linarith)
  omega

def effectiveLevel (A γ ell omega : ℝ) :=
  A/(4*Real.pi*γ*ell^2)*(1-γ^2*omega^2/(4*Real.pi^2))

/-- Even the smooth toy profile with uniform input area and
Ω(θ)=ω sinθ is nonconstant between pole and equator, regardless of
how large the input area is. (Not asserted to solve the Kerr equations.) -/
theorem profile_needs_discretization {A γ ell ω : ℝ}
    (ha : 0<A) (hg : 0<γ) (hl : 0<ell) (ho : ω≠0) :
    ¬(∀θ : Set.Icc (0:ℝ) Real.pi, ∃k : ℕ, effectiveLevel A γ ell (ω*Real.sin θ)=k) := by
  intro h
  let F : Set.Icc (0:ℝ) Real.pi→ℝ:=fun θ=>effectiveLevel A γ ell (ω*Real.sin θ)
  have hh : Continuous F := by unfold F effectiveLevel;fun_prop
  let x : Set.Icc (0:ℝ) Real.pi:=⟨0,by constructor <;>linarith [Real.pi_pos]⟩
  let y : Set.Icc (0:ℝ) Real.pi:=⟨Real.pi/2,by constructor <;>linarith [Real.pi_pos]⟩
  letI : PreconnectedSpace (Set.Icc (0:ℝ) Real.pi) := Subtype.preconnectedSpace isPreconnected_Icc
  have he := continuous_integer_level F hh h x y
  simp only [F,x,y,Real.sin_zero,Real.sin_pi_div_two,mul_zero,mul_one,effectiveLevel] at he
  have hw : 0<A/(4*Real.pi*γ*ell^2) := by positivity
  have hw' : 0<γ^2*ω^2/(4*Real.pi^2) := by positivity [sq_pos_of_ne_zero ho]
  simp at he
  nlinarith [mul_pos hw hw']

end
end LQG.Phenomenology.Horizon.Patch

#print axioms LQG.Phenomenology.Horizon.Patch.cut
#print axioms LQG.Phenomenology.Horizon.Patch.profile_needs_discretization
