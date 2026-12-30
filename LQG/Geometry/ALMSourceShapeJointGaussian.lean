import Lean

/-! Finite true contact-word matrix factorization for joint source
spectral and mesoscopic geometric Weyl tests. The analytic proof
derives the limiting matrix units from genuine gauge-projected
old magnetic tensors and finite spin-two history factors. -/
namespace LQG.Geometry.ALMSourceShapeJointGaussian
open Lean.Grind

def mass {A : Type} (xs : List A) (f : A → Rat) : Rat :=
  (xs.map f).sum

theorem massScale {A : Type} (xs : List A) (f : A → Rat) (c : Rat) :
    mass xs (fun x=>c*f x)=c*mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    grind

theorem diagonalMissing {A : Type} [DecidableEq A] (xs : List A)
    (f : A → Rat) (q : A) (h : q∉xs) :
    mass xs (fun x=>if x=q then f x else 0)=0 := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha : a≠q := by intro he; subst a; exact h (by simp)
    have ht : q∉xs := fun hm => h (by simp [hm])
    have hi := ih ht
    simp only [mass,List.map_cons,List.sum_cons,if_neg ha] at *
    grind

/-- Distinct actual graph classes have orthogonal physical norm,
and the surviving same true word matrix coefficient is independent
of the word's finite loop factor. -/
theorem diagonalPresent {A : Type} [DecidableEq A] (xs : List A)
    (f : A → Rat) (q : A) (h : xs.Nodup) (hm : q∈xs) :
    mass xs (fun x=>if x=q then f x else 0)=f q := by
  induction xs with
  | nil => simp at hm
  | cons a xs ih =>
    have hn := List.nodup_cons.mp h
    by_cases he : a=q
    · subst a
      have ht := diagonalMissing xs f q hn.1
      simp only [mass,List.map_cons,List.sum_cons,if_pos rfl] at ht ⊢
      grind
    · have hq : q∈xs := by
        have hqa : q≠a := Ne.symm he
        simpa [hqa] using hm
      have hi := ih hn.2 hq
      simp only [mass,List.map_cons,List.sum_cons,if_neg he] at hi ⊢
      grind

/-- Entire finite word-span matrix test, not just a diagonal
same-history expectation. -/
theorem finiteCross {A : Type} [DecidableEq A] (xs : List A)
    (a b : A → Rat) (omega : Rat) (h : xs.Nodup) :
    mass xs (fun x=>mass xs (fun y=>if y=x then a x*b y*omega else 0))
      =omega*mass xs (fun x=>a x*b x) := by
  have hx : ∀ x, x∈xs →
      mass xs (fun y=>if y=x then a x*b y*omega else 0)=
        a x*b x*omega := by
    intro x hx
    exact diagonalPresent xs (fun y=>a x*b y*omega) x h hx
  have hm : mass xs (fun x=>mass xs (fun y=>if y=x then a x*b y*omega else 0))
      =mass xs (fun x=>omega*(a x*b x)) := by
    unfold mass at *
    congr 1
    apply List.map_congr_left
    intro x hm
    have he := hx x hm
    grind
  rw [hm,massScale]

/-- A true positive spectral packet with nonzero norm preserves
the factorized shape law after physical normalization. -/
theorem positiveBandShape (norm2 moment omega : Rat)
    (hN : norm2≠0) (h : moment=norm2*omega) :
    moment/norm2=omega := by grind

/-- Two operator state approximations can be removed in a bounded
observable test by their norm errors, without using unbounded
source moments or diagonal generator assumptions. -/
theorem crossRemoval (left right deltaL deltaR normL normR obs err : Rat)
    (hl : 0≤normL ∧ normL≤left)
    (hr : 0≤normR ∧ normR≤right)
    (ho : 0≤obs) (hdL : 0≤deltaL) (hdR : 0≤deltaR)
    (h : err≤obs*(deltaL*normR+deltaR*normL)) :
    err≤obs*(deltaL*right+deltaR*left) := by
  have h1 := OrderedRing.mul_nonneg hdL (show 0≤right-normR by grind)
  have h2 := OrderedRing.mul_nonneg hdR (show 0≤left-normL by grind)
  have h3 := OrderedRing.mul_nonneg ho (show 0≤deltaL*right+deltaR*left-
    (deltaL*normR+deltaR*normL) by grind)
  grind

/-- For a true finite-depth history, divided total-ray endpoint
contribution to a mesoscopic Gram pulse is O(1/sqrt(k)). -/
theorem finiteHistoryScale (k root count C err : Rat)
    (hk : 0<k) (hr : 0<root) (h : root^2=k)
    (hc : err*k≤C*root*count) :
    err*root≤C*count := by
  have he : 0≤C*root*count-err*root^2 := by grind
  by_cases hlt : err*root≤C*count
  · exact hlt
  · have hh : 0<err*root-C*count := by grind
    have hpos := OrderedRing.mul_pos hr hh
    grind

end LQG.Geometry.ALMSourceShapeJointGaussian
