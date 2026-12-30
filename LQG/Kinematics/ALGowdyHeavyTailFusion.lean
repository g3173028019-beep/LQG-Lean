import Std.Tactic
/-! The finite Gaussian interpolation estimate for physical Gowdy length
dipoles, including infinite-variance subcritical lengths: positive
truncation caps the TOTAL derivative rather than bounding each oscillator
or assuming a second moment for the untruncated geometry. -/
namespace LQG.Kinematics.GowdyHeavyTailFusion
open Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
  [Std.IsLinearOrder R] [OrderedRing R]

def total {I : Type} : List I → (I → R) → R
  | [], _ => 0
  | i::rest, f => f i + total rest f

theorem mono {I : Type} (l : List I) (f g : I → R) (h : ∀ i, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => dsimp [total]; grind
  | cons i rest ih =>
    dsimp [total]
    have step := h i
    grind

theorem scaled {I : Type} (l : List I) (a : R) (f : I → R) :
    total l (fun i => a*f i) = a*total l f := by
  induction l with
  | nil => dsimp [total]; grind
  | cons i rest ih => dsimp [total]; rw [ih]; grind

theorem nonneg {I : Type} (l : List I) (f : I → R) (hf : ∀ i, 0≤f i) :
    0 ≤ total l f := by
  induction l with
  | nil => dsimp [total]; grind
  | cons i rest ih => dsimp [total]; have hi := hf i; grind

theorem monotone_weight (a b w : R) (h : a≤b) (hw : 0≤w) : a*w≤b*w := by
  have p := OrderedRing.mul_nonneg (show 0≤b-a by grind) hw
  grind

def crossTerm {I J : Type} (l : List I) (r : List J) (u : I → R)
    (v : J → R) (k : I → J → R) : R :=
  total l (fun i => total r (fun j => k i j * v j) * u i)

/-- The actual finite interpolation derivative is this contraction of
the cross covariance with the two nonnegative cap gradients. -/
theorem cross_bound {I J : Type} (l : List I) (r : List J) (u : I → R)
    (v : J → R) (k : I → J → R) (D : R)
    (hu : ∀i, 0≤u i) (hv : ∀j, 0≤v j) (hk : ∀i j, k i j ≤ D) :
    crossTerm l r u v k ≤ (D*total r v)*total l u := by
  rw [←scaled l (D*total r v) u]
  apply mono
  intro i
  apply monotone_weight _ _ _ _ (hu i)
  rw [←scaled r D v]
  apply mono
  intro j
  exact monotone_weight _ _ _ (hk i j) (hv j)

noncomputable def capSlope (s T : R) : R := by
  classical
  exact if s<T then 1 else 0

theorem capped_influence {I : Type} (l : List I) (u : I → R) (T : R)
    (hT : 0≤T) :
    total l (fun i => capSlope (total l u) T * u i) ≤ T := by
  rw [scaled]
  by_cases hs : total l u < T
  · simp [capSlope,hs]; grind
  · simp [capSlope,hs]; grind

theorem bounded_cap_cov {I J : Type} (l : List I) (r : List J) (u : I → R)
    (v : J → R) (k : I → J → R) (D T : R)
    (hu : ∀i, 0≤u i) (hv : ∀j, 0≤v j) (hk : ∀i j, k i j ≤ D)
    (hD : 0≤D) (hT : 0≤T) (hl : total l u ≤ T) (hr : total r v ≤ T) :
    crossTerm l r u v k ≤ D*T*T := by
  have a := cross_bound l r u v k D hu hv hk
  have b := monotone_weight _ _ D hr hD
  have c := monotone_weight _ _ (total l u) (show D*total r v ≤ D*T by grind) (nonneg l u hu)
  have d := monotone_weight _ _ (D*T) hl (OrderedRing.mul_nonneg hD hT)
  grind
#print axioms cross_bound
#print axioms capped_influence
#print axioms bounded_cap_cov
end LQG.Kinematics.GowdyHeavyTailFusion
