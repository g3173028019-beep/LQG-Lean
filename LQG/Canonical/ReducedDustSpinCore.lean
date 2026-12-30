import LQG.Canonical.ReducedDustActualPositiveHamiltonian
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Spin-network finite-span realization of the operator-domain input
used by `ReducedDustActualPositiveHamiltonian`. The normalized spin
network Hilbert basis on a fixed graph is the standard Peter–Weyl basis
with the Gauss invariant intertwiners. For finite holonomy/volume words
only the actual finite matrix columns and their entrywise adjoint
identity must be supplied. Density, common domain and linear extension
of that adjoint identity are proved here. -/
namespace LQG.Canonical.ReducedDustSpinCore
open Set
open scoped InnerProductSpace
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ ι : Type*} [Fintype ι]

def spinCore (b : HilbertBasis κ ℂ H) : Submodule ℂ H := Submodule.span ℂ (Set.range b)

def spinBasis (b : HilbertBasis κ ℂ H) : Module.Basis κ ℂ (spinCore b) :=
  Module.Basis.span b.orthonormal.linearIndependent

@[simp] theorem spinBasis_coe (b : HilbertBasis κ ℂ H) (i : κ) :
    ((spinBasis b i : spinCore b) : H) = b i := Module.Basis.coe_span_apply _ _

theorem spinCore_dense (b : HilbertBasis κ ℂ H) : Dense (spinCore b : Set H) := by
  rw [dense_iff_closure_eq]
  exact congrArg (fun S : Submodule ℂ H => (S : Set H)) b.dense_span

/-- Each column is an actual finite spin-network linear combination.
The canonical linear extension acts on precisely the dense finite span,
not all of the Hilbert space. -/
def spinWord (b : HilbertBasis κ ℂ H) (cols : κ → spinCore b) : H →ₗ.[ℂ] H where
  domain := spinCore b
  toFun := (spinCore b).subtype.comp ((spinBasis b).constr ℂ cols)

@[simp] theorem spinWord_basis (b : HilbertBasis κ ℂ H) (cols : κ → spinCore b) (i : κ) :
    spinWord b cols (spinBasis b i) = (cols i : H) := by
  change ((spinBasis b).constr ℂ cols (spinBasis b i) : H) = cols i
  rw [Module.Basis.constr_basis]

theorem spinWord_preserves (b : HilbertBasis κ ℂ H) (cols : κ → spinCore b)
    (x : (spinWord b cols).domain) : spinWord b cols x ∈ spinCore b :=
  ((spinBasis b).constr ℂ cols x).property

/-- Entrywise Hilbert adjoint identity on spin-network basis columns
extends to *all* finite spin-network vectors by two linear basis
extensions (conjugation handles the first argument). -/
theorem spinWord_formalAdjoint (b : HilbertBasis κ ℂ H) (cols adjcols : κ → spinCore b)
    (h : ∀ i j, inner ℂ (cols i : H) (b j) = inner ℂ (b i) (adjcols j : H)) :
    (spinWord b cols).IsFormalAdjoint (spinWord b adjcols) := by
  let T := spinWord b cols
  let F := spinWord b adjcols
  have hfixed : ∀ (i : κ) (y : spinCore b),
      inner ℂ (T (spinBasis b i)) y.val = inner ℂ (spinBasis b i).val (F y) := by
    intro i y
    let f : spinCore b →ₗ[ℂ] ℂ := (innerₛₗ ℂ (T (spinBasis b i))).comp (spinCore b).subtype
    let g : spinCore b →ₗ[ℂ] ℂ := (innerₛₗ ℂ (spinBasis b i).val).comp F.toFun
    have fe : f = g := by
      apply (spinBasis b).ext
      intro j
      change inner ℂ (T (spinBasis b i)) (spinBasis b j).val =
        inner ℂ (spinBasis b i).val (F (spinBasis b j))
      simpa [T,F] using h i j
    exact congrArg (fun k : spinCore b →ₗ[ℂ] ℂ => k y) fe
  intro x y
  let f : spinCore b →ₗ[ℂ] ℂ := (innerₛₗ ℂ y.val).comp T.toFun
  let g : spinCore b →ₗ[ℂ] ℂ := (innerₛₗ ℂ (F y)).comp (spinCore b).subtype
  have fe : f = g := by
    apply (spinBasis b).ext
    intro i
    change inner ℂ y.val (T (spinBasis b i)) = inner ℂ (F y) (spinBasis b i).val
    rw [← inner_conj_symm, ← inner_conj_symm (F y) (spinBasis b i).val]
    exact congrArg star (hfixed i y)
  have hh : inner ℂ y.val (T x) = inner ℂ (F y) x.val := congrArg (fun k : spinCore b →ₗ[ℂ] ℂ => k x) fe
  rw [← inner_conj_symm, ← inner_conj_symm x.val (F y)]
  exact congrArg star hh

/-- Derives every common native-core assumption from actual basis
columns. No claimed dense or self-adjoint word is assumed. -/
theorem nativeCoreFromColumns (b : HilbertBasis κ ℂ H)
    (cols adjcols : ι → κ → spinCore b)
    (h : ∀ v i j, inner ℂ (cols v i : H) (b j) = inner ℂ (b i) (adjcols v j : H)) :
    NativeWordCore (spinCore b) (fun v => spinWord b (cols v)) (fun v => spinWord b (adjcols v)) :=
  ⟨spinCore_dense b, fun _ => rfl, fun _ => rfl,
    fun v => spinWord_formalAdjoint b _ _ (h v), fun v => spinWord_preserves b (cols v)⟩

/-- Full positive Hamiltonian and physical Stone dynamics now start
from finite oriented spin-network word columns; the remaining standard
spectral/Stone inputs are universal Hilbert theorems only. -/
theorem positivePropagationFromSpinColumns (roots : SpectralOcticRoot H) (stone : StoneTheorem H)
    (b : HilbertBasis κ ℂ H) (cols adjcols : ι → κ → spinCore b)
    (h : ∀ v i j, inner ℂ (cols v i : H) (b j) = inner ℂ (b i) (adjcols v j : H)) :
    ∃ R : ι → H →ₗ.[ℂ] H, (∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧
       ∀ x y : H, powerGraph (R v) 8 x y ↔ (x,y) ∈
        (LQG.Canonical.ReducedDustGramOperator.gram (spinWord b (cols v)).closure).graph) ∧
      IsSelfAdjoint (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R)) ∧
      Positive (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R)) ∧
      Nonempty (PhysicalStoneGroup (LQG.Canonical.ReducedDustGramOperator.gram
        (LQG.Canonical.ReducedDustHilbertOperators.stack R))) :=
  original_positive_propagation roots stone (spinCore b) _ _ (nativeCoreFromColumns b cols adjcols h)

#print axioms spinCore_dense
#print axioms spinWord_basis
#print axioms spinWord_preserves
#print axioms spinWord_formalAdjoint
#print axioms nativeCoreFromColumns
#print axioms positivePropagationFromSpinColumns
end
end LQG.Canonical.ReducedDustSpinCore
