import Mathlib.Tactic

/-!
# Real Holst operator and the vacuum connection equation
Conventions: in an oriented Lorentz-orthonormal frame a bivector is its boost and rotation
triple, and internal star sends (u,v) to (-v,u). Holst's Eq. (2),
https://arxiv.org/html/gr-qc/9511026v1, uses I - α⋆; α = 1/γ in this notation.
The second part proves, rather than presupposes, torsion zero from D(eᴵ ∧ eᴶ) = 0 in an
invertible tetrad frame. A degenerate tetrad and fermionic spin current are not covered.
-/
namespace LQG.Canonical
noncomputable section

abbrev V3 := Fin 3 → ℝ
abbrev Bivector := V3 × V3

def internalStar (X : Bivector) : Bivector := (-X.2, X.1)
def holstMap (α : ℝ) (X : Bivector) : Bivector := X - α • internalStar X
def holstInv (α : ℝ) (Y : Bivector) : Bivector :=
  (1 + α^2)⁻¹ • (Y + α • internalStar Y)

theorem internalStar_sq (X : Bivector) : internalStar (internalStar X) = -X := by
  cases X; rfl

theorem holst_leftInv (α : ℝ) (X : Bivector) : holstInv α (holstMap α X) = X := by
  have h : 1 + α^2 ≠ 0 := by positivity
  apply Prod.ext <;> funext i <;>
    simp [holstInv, holstMap, internalStar, smul_eq_mul] <;> field_simp <;> ring

theorem holst_rightInv (α : ℝ) (Y : Bivector) : holstMap α (holstInv α Y) = Y := by
  have h : 1 + α^2 ≠ 0 := by positivity
  apply Prod.ext <;> funext i <;>
    simp [holstInv, holstMap, internalStar, smul_eq_mul] <;> field_simp <;> ring

theorem holst_bijective (α : ℝ) : Function.Bijective (holstMap α) :=
  ⟨(show Function.LeftInverse (holstInv α) (holstMap α) from holst_leftInv α).injective,
   (show Function.RightInverse (holstInv α) (holstMap α) from holst_rightInv α).surjective⟩

private def kd (i j : Fin 4) : ℝ := if i = j then 1 else 0

/-- Torsion components with the internal first index already in a nondegenerate coframe. -/
abbrev TorsionComponents := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- Components of Tᴵ ∧ eᴶ on (a,b,c) in the tetrad frame. -/
def torsionWedge (T : TorsionComponents) (i j a b c : Fin 4) : ℝ :=
  T i a b * kd j c + T i b c * kd j a + T i c a * kd j b

def CartanVacuum (T : TorsionComponents) : Prop :=
  ∀ i j a b c, torsionWedge T i j a b c = torsionWedge T j i a b c

private theorem twoMore : ∀ a b : Fin 4, a ≠ b →
    ∃ j k : Fin 4, j ≠ a ∧ j ≠ b ∧ k ≠ a ∧ k ≠ b ∧ j ≠ k := by decide

private theorem oneMore : ∀ a b i : Fin 4, a ≠ b → i ≠ a → i ≠ b →
    ∃ j : Fin 4, j ≠ a ∧ j ≠ b ∧ j ≠ i := by decide

private theorem trace_opposite (T : TorsionComponents)
    (hsk : ∀ i a b, T i a b = -T i b a) (hc : CartanVacuum T)
    {a b j : Fin 4} (hab : a ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    T a a b = -T j j b := by
  have hh := hc a j a b j
  simpa [torsionWedge, kd, hab, hja, hjb, Ne.symm hja, hsk j b j] using hh

private theorem trace_zero (T : TorsionComponents)
    (hsk : ∀ i a b, T i a b = -T i b a) (hc : CartanVacuum T)
    {a b : Fin 4} (hab : a ≠ b) : T a a b = 0 := by
  obtain ⟨j,k,hja,hjb,hka,hkb,hjk⟩ := twoMore a b hab
  have h₁ := trace_opposite T hsk hc hab hja hjb
  have h₂ := trace_opposite T hsk hc hjb hjk.symm hkb
  have h₃ := trace_opposite T hsk hc hkb hka.symm hab
  linarith

/-- The Cartan vacuum equation has *only* zero torsion in tetrad dimension four.
The proof uses all antisymmetric pairs, in particular the three independent trace
relations for each fixed second index; no metric field, equations for e, or special
choice of curvature has entered. -/
theorem cartanVacuum_iff_zero (T : TorsionComponents)
    (hsk : ∀ i a b, T i a b = -T i b a) : CartanVacuum T ↔ T = 0 := by
  constructor
  · intro hc
    funext i a b
    change T i a b = 0
    by_cases hab : a = b
    · subst b; have ht := hsk i a a; linarith
    by_cases hia : i = a
    · subst i; exact trace_zero T hsk hc hab
    by_cases hib : i = b
    · subst i; rw [hsk b a b, trace_zero T hsk hc (Ne.symm hab), neg_zero]
    obtain ⟨j,hja,hjb,hji⟩ := oneMore a b i hab hia hib
    have hh := hc i j a b j
    simpa [torsionWedge, kd, hja, hjb, hji.symm, hia, hib] using hh
  · rintro rfl; intro i j a b c; simp [torsionWedge]

#print axioms holst_bijective
#print axioms cartanVacuum_iff_zero

end
end LQG.Canonical
