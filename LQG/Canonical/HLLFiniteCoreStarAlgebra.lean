import LQG.Canonical.HLLNativeFiniteWords

/-! The literal finite-spin HLL words are an algebra of operators that
admit adjoints on the same finite-spin span. Build the actual star
algebra instead of treating adjoint as a synthetic matrix symbol.
This supports the original local gauge covariance calculation. -/
namespace LQG.Canonical.HLLFiniteCoreStarAlgebra
open scoped InnerProductSpace
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*} (b : HilbertBasis κ ℂ H)

abbrev End := Module.End ℂ (spinCore b)

def Pair (A B : End b) : Prop := ∀ x y : spinCore b,
  inner ℂ (A x : H) y.val = inner ℂ x.val (B y : H)

theorem pair_symm {A B : End b} (h : Pair b A B) : Pair b B A := by
  intro x y
  rw [← inner_conj_symm, ← h y x, inner_conj_symm]

theorem pair_unique {A B C : End b} (hB : Pair b A B) (hC : Pair b A C) : B = C := by
  ext x
  have h : ∀ y : spinCore b, inner ℂ y.val ((B x : H) - (C x : H)) = 0 := by
    intro y
    rw [inner_sub_right, ← hB y x, ← hC y x, sub_self]
  have hh := h (B x - C x)
  change inner ℂ ((B x : H) - (C x : H)) ((B x : H) - (C x : H)) = 0 at hh
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

theorem pair_mul {A B C D : End b} (h₁ : Pair b A B) (h₂ : Pair b C D) : Pair b (A*C) (D*B) := by
  intro x y
  exact (h₁ (C x) y).trans (h₂ x (B y))

theorem pair_add {A B C D : End b} (h₁ : Pair b A B) (h₂ : Pair b C D) : Pair b (A+C) (B+D) := by
  intro x y
  simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right]
  rw [h₁ x y,h₂ x y]

theorem pair_smul {A B : End b} (h : Pair b A B) (c : ℂ) : Pair b (c • A) (star c • B) := by
  intro x y
  simp only [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_left, inner_smul_right]
  rw [h x y]
  rfl

/-- Genuine algebra of all finite-spin core endomorphisms with a
core-valued formal adjoint. Its multiplication is literal composition. -/
def coreAlgebra : Subalgebra ℂ (End b) where
  carrier := {A | ∃ B, Pair b A B}
  mul_mem' := by rintro A C ⟨B,hB⟩ ⟨D,hD⟩; exact ⟨D*B,pair_mul b hB hD⟩
  one_mem' := ⟨1,by intro x y; rfl⟩
  add_mem' := by rintro A C ⟨B,hB⟩ ⟨D,hD⟩; exact ⟨B+D,pair_add b hB hD⟩
  zero_mem' := ⟨0,by intro x y; simp⟩
  algebraMap_mem' c := by
    refine ⟨star c • 1,?_⟩
    rw [Module.algebraMap_end_eq_smul_id]
    exact pair_smul b (A := 1) (B := 1) (by intro x y; rfl) c

abbrev ACore := ↥(coreAlgebra b)

/-- On the actual dense core, a core-valued adjoint is unique. -/
def coreStar (A : ACore b) : ACore b :=
  ⟨A.property.choose, ⟨A.val, pair_symm b A.property.choose_spec⟩⟩

theorem coreStar_pair (A : ACore b) : Pair b A.val (coreStar b A).val := A.property.choose_spec

theorem coreStar_eq (A : ACore b) (B : End b) (h : Pair b A.val B) :
    (coreStar b A).val = B := pair_unique b (coreStar_pair b A) h

instance : StarRing (ACore b) where
  star := coreStar b
  star_involutive A := by
    apply Subtype.ext
    exact coreStar_eq b _ _ (pair_symm b (coreStar_pair b A))
  star_mul A C := by
    apply Subtype.ext
    exact coreStar_eq b _ _ (pair_mul b (coreStar_pair b A) (coreStar_pair b C))
  star_add A C := by
    apply Subtype.ext
    exact coreStar_eq b _ _ (pair_add b (coreStar_pair b A) (coreStar_pair b C))

instance : StarModule ℂ (ACore b) where
  star_smul c A := by
    apply Subtype.ext
    exact coreStar_eq b _ _ (pair_smul b (coreStar_pair b A) c)

/-- Embedding of the literal HLL word into the concrete adjoint algebra. -/
def ofWord (W : Word b) : ACore b := ⟨W.forward,⟨W.backward,W.pairing⟩⟩

@[simp] theorem ofWord_star (W : Word b) : ofWord b (adj W) = star (ofWord b W) := by
  apply Subtype.ext
  exact (coreStar_eq b (ofWord b W) W.backward W.pairing).symm

@[simp] theorem ofWord_add (A B : Word b) : ofWord b (add A B) = ofWord b A + ofWord b B := rfl
@[simp] theorem ofWord_comp (A B : Word b) : ofWord b (comp A B) = ofWord b A * ofWord b B := rfl
@[simp] theorem ofWord_scale (c : ℂ) (A : Word b) : ofWord b (scale c A) = c • ofWord b A := rfl
@[simp] theorem ofWord_unit : ofWord b (unit b) = 1 := rfl
@[simp] theorem ofWord_sub (A B : Word b) : ofWord b (sub A B) = ofWord b A - ofWord b B := by
  apply Subtype.ext
  change A.forward + (-1 : ℂ) • B.forward = A.forward - B.forward
  calc
    _ = A.forward + -B.forward := congrArg (fun z : End b => A.forward + z) (neg_one_smul ℂ B.forward)
    _ = _ := (sub_eq_add_neg _ _).symm
@[simp] theorem ofWord_comm (A B : Word b) :
    ofWord b (HLLNativeFiniteWords.comm A B) = ofWord b A * ofWord b B - ofWord b B * ofWord b A := by
  simp [HLLNativeFiniteWords.comm]
@[simp] theorem ofWord_sum {I : Type*} [Fintype I] (f : I → Word b) :
    ofWord b (sumW f) = ∑ i, ofWord b (f i) := by
  apply Subtype.ext
  simp [ofWord,sumW]

/-- Actual finite-core gauge isometry gives a unitary element of the
adjoint algebra: its star is the genuine inverse. -/
def ofIsometry (U : spinCore b ≃ₗᵢ[ℂ] spinCore b) : ACore b :=
  ⟨U.toLinearEquiv.toLinearMap,⟨U.symm.toLinearEquiv.toLinearMap,by
    intro x y
    change inner ℂ (U x : H) y.val = inner ℂ x.val (U.symm y : H)
    have he := U.inner_map_map x (U.symm y)
    rw [U.apply_symm_apply] at he
    exact he⟩⟩

theorem star_isometry (U : spinCore b ≃ₗᵢ[ℂ] spinCore b) :
    star (ofIsometry b U) = ofIsometry b U.symm := by
  apply Subtype.ext
  apply coreStar_eq b
  intro x y
  change inner ℂ (U x : H) y.val = inner ℂ x.val (U.symm y : H)
  have he := U.inner_map_map x (U.symm y)
  rw [U.apply_symm_apply] at he
  exact he

#print axioms pair_unique
#print axioms coreStar_eq
#print axioms ofWord_star
#print axioms ofWord_sum
end
end LQG.Canonical.HLLFiniteCoreStarAlgebra
