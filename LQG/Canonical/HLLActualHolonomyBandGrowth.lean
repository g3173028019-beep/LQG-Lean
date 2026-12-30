import LQG.Canonical.HLLActualHaarHolonomyNorm
import LQG.Canonical.HLLActualSpinCutProjection

/-! Actual finite Haar spin-cap selection and boundedness of the
forward and reverse fundamental words, now on whole finite cuts. -/
namespace LQG.Canonical.HLLActualHolonomyBandGrowth
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open HLLActualGaussSpinCore HLLActualHaarHolonomyWord HLLActualHaarHolonomyNorm
open HLLActualSpinCutProjection HLLNativeFiniteWords ReducedDustSpinCore
open scoped InnerProductSpace
noncomputable section
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis I ℂ H) (cap : I→ℕ)

theorem cut_of_coefficients (x : spinCore b) (J : ℕ)
    (h : ∀ i,inner ℂ (b i) x.val≠0 → cap i≤J) :
    x.val∈cut b cap J := by
  classical
  have he : column b ((spinBasis b).repr x)=x := LinearEquiv.symm_apply_apply _ _
  rw [←he]
  change (column b ((spinBasis b).repr x)).val ∈ _
  rw [column]
  -- column uses the linear combination map in the actual algebraic span
  rw [Module.Basis.repr_symm_apply]
  change (((spinBasis b).repr x).sum (fun i c=>c • spinBasis b i):spinCore b).val ∈ _
  rw [Finsupp.sum,Submodule.coe_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [Submodule.coe_smul,spinBasis_coe]
  apply Submodule.smul_mem
  have hn := h i (by rw [repr_inner]; exact Finsupp.mem_support_iff.mp hi)
  exact Submodule.subset_span ⟨i,hn,rfl⟩

theorem banded_cut (W : Word b) (r : ℕ)
    (h : Banded cap r (fun i j=>inner ℂ (b i) (W.forward (spinBasis b j):H)))
    (J : ℕ) (x : spinCore b) (hx : x.val∈cut b cap J) :
    (W.forward x).val∈cut b cap (J+r) := by
  have hspan : ∀ z (hz : z∈cut b cap J), ((W.forward ⟨z,cut_le_core b cap J hz⟩):H)∈cut b cap (J+r) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,hi,rfl⟩ := hz
      have hb : (⟨b i,cut_le_core b cap J (Submodule.subset_span ⟨i,hi,rfl⟩)⟩:spinCore b)=spinBasis b i :=
        Subtype.ext (spinBasis_coe b i).symm
      rw [hb]
      apply cut_of_coefficients b cap
      intro k hk
      exact (h k i hk).1.trans (Nat.add_le_add_right hi r)
    | zero =>
      change ((W.forward 0):H)∈cut b cap (J+r)
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a c ha hc ia ic =>
      have he : (⟨a+c,cut_le_core b cap J (Submodule.add_mem _ ha hc)⟩:spinCore b)=
        (⟨a,cut_le_core b cap J ha⟩:spinCore b)+(⟨c,cut_le_core b cap J hc⟩:spinCore b) := rfl
      rw [he,map_add,Submodule.coe_add]
      exact Submodule.add_mem _ ia ic
    | smul c a ha ih =>
      have he : (⟨c•a,cut_le_core b cap J (Submodule.smul_mem _ c ha)⟩:spinCore b)=
        c • (⟨a,cut_le_core b cap J ha⟩:spinCore b) := rfl
      rw [he,map_smul,Submodule.coe_smul]
      exact Submodule.smul_mem _ _ ih
  exact hspan x.val hx

theorem adj_banded (W : Word b) (r : ℕ)
    (h : Banded cap r (fun i j=>inner ℂ (b i) (W.forward (spinBasis b j):H))) :
    Banded cap r (fun i j=>inner ℂ (b i) ((adj W).forward (spinBasis b j):H)) := by
  intro i j hij
  have he : inner ℂ (b i) ((adj W).forward (spinBasis b j):H) =
      star (inner ℂ (b j) (W.forward (spinBasis b i):H)) := by
    rw [←spinBasis_coe b i,←spinBasis_coe b j]
    change inner ℂ (spinBasis b i : H) (W.backward (spinBasis b j):H)=_
    rw [←W.pairing,←inner_conj_symm]
    rfl
  have hn : inner ℂ (b j) (W.forward (spinBasis b i):H)≠0 := by
    intro hz; apply hij; change inner ℂ (b i) ((adj W).forward (spinBasis b j):H)=0; rw [he,hz,star_zero]
  exact (h j i hn).symm

variable {E : Type} [Fintype E]
def rawCap (s : E→Label) := maxSpin (fun (t:E→Label) e=>(t e).twiceJ) s

theorem entry_cut (e : E) (i j : Fin 2) (J : ℕ) (x : preCore (E:=E))
    (hx : x.val∈cut (basis E) rawCap J) :
    ((entryWord e i j).forward x).val∈cut (basis E) rawCap (J+1) ∧
      ((entryWord e i j).backward x).val∈cut (basis E) rawCap (J+1) :=
  ⟨banded_cut (basis E) rawCap _ 1 (entryWord_fundamental_banded e i j) J x hx,
  banded_cut (basis E) rawCap (adj (entryWord e i j)) 1
    (adj_banded (basis E) rawCap _ 1 (entryWord_fundamental_banded e i j)) J x hx⟩

#print axioms entry_cut
end
end LQG.Canonical.HLLActualHolonomyBandGrowth
