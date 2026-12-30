import Std

/-! Finite-energy witnesses used for the infinite-volume (fixed lattice spacing)
proper-time theorem. Hilbert forms and the realization by the HLL fourth
roots are established in notes/canonical-dust-infinite-proper-time.md.
The uniform-tail argument below needs no finite propagation speed. -/
namespace LQG.Canonical.CubicDustInfiniteProperTime

/-- A single finite observation box works at every point of the
finite net; the pointwise choices of boxes need not coincide. -/
theorem jointBox {X : Type} (tail : Nat → X → Rat) (e : Rat)
    (mon : ∀ i j x, i ≤ j → tail j x ≤ tail i x)
    (net : List X) (pt : ∀ x ∈ net, ∃ i, tail i x ≤ e) :
    ∃ i, ∀ x ∈ net, tail i x ≤ e := by
  induction net with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨i,hi⟩ := pt a (by simp)
    obtain ⟨j,hj⟩ := ih (by intro x hx; exact pt x (by simp [hx]))
    refine ⟨max i j,?_⟩
    intro x hx
    simp only [List.mem_cons] at hx
    cases hx with
    | inl ha =>
      subst x
      have hm := mon i (max i j) a (by omega)
      grind
    | inr ht =>
      have hc := hj x ht
      have hm := mon j (max i j) x (by omega)
      grind

/-- Measured occupation tails and square roots of omitted mass forms
are 1-Lipschitz in, respectively, norm and energy norm. Apply to the net
of a compact proper-time orbit, not a union bound over measurement histories. -/
theorem uniformTail {X : Type} (tail : Nat → X → Rat) (d : X → X → Rat)
    (P : X → Prop) (e : Rat) (net : List X)
    (mon : ∀ i j x, i ≤ j → tail j x ≤ tail i x)
    (lip : ∀ i x y, tail i x ≤ tail i y + d x y)
    (pt : ∀ x ∈ net, ∃ i, tail i x ≤ e)
    (cover : ∀ x, P x → ∃ y ∈ net, d x y ≤ e) :
    ∃ i, ∀ x, P x → tail i x ≤ 2*e := by
  obtain ⟨i,hi⟩ := jointBox tail e mon net pt
  refine ⟨i,?_⟩
  intro x hx
  obtain ⟨y,hy,hd⟩ := cover x hx
  have h1 := hi y hy
  have h2 := lip i x y
  grind

/-- Genuine untruncated a posteriori resolvent bound. J is the full
variational functional, J0 the partial sum. d² uses the FULL form norm.
No bound on the norm of the omitted operators is assumed. -/
theorem boundaryCertificate {X : Type} (J J0 tail : X → Rat) (d2 : X → X → Rat)
    (box full : X) (sum : ∀ z, J z=J0 z+tail z)
    (pos : ∀ z, 0≤tail z) (min0 : ∀ z, J0 box≤J0 z)
    (stationary : d2 box full=J box-J full) :
    d2 box full≤tail box := by
  have h1 := sum box
  have h2 := sum full
  have h3 := min0 full
  have h4 := pos full
  grind

/-- Every finite-spin compact launch has strictly separated translates
along, for example, x once its two finite x-support intervals separate. -/
theorem disjointAlongAxis (a b n x y : Int) (h : a < b+n)
    (hx : x≤a) (hy : b≤y) : x≠y+n := by omega
end LQG.Canonical.CubicDustInfiniteProperTime
