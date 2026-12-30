import Std

/-! A finite weighted Schur bound underlying the localized quantum dwell
estimate. The Hilbert-space spectral theorem, actual Gauss geometry and
time-window inversion are in the proof note. -/

namespace LQG.Canonical.CubicDustFiniteVolumeDwell

private def total (f : α → Rat) : List α → Rat
  | [] => 0
  | a::as => f a+total f as

private theorem mono {f g : α→Rat} (xs : List α)
    (h : ∀ i∈xs, f i ≤ g i) : total f xs ≤ total g xs := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [total]; grind

private theorem ext {f g : α→Rat} (xs : List α) (h : ∀i, f i=g i) :
    total f xs=total g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total,ih,h]

private theorem add (f g : α→Rat) (xs : List α) :
    total (fun i => f i+g i) xs=total f xs+total g xs := by
  induction xs with
  | nil => simp [total]; grind
  | cons i xs ih => simp only [total,ih]; grind

private theorem scale (c : Rat) (f : α→Rat) (xs : List α) :
    total (fun i => c*f i) xs=c*total f xs := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons i xs ih => simp only [total,ih]; grind

private theorem zero (xs : List α) : total (fun _ : α => (0:Rat)) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [total,ih] <;> grind

private theorem swap (F : α→β→Rat) (xs : List α) (ys : List β) :
    total (fun i => total (F i) ys) xs =
    total (fun j => total (fun i => F i j) xs) ys := by
  induction xs with
  | nil => simp only [total,zero]
  | cons i xs ih =>
    simp only [total,ih]
    symm
    exact add (F i) (fun j => total (fun k => F k j) xs) ys

private def plane (F : α→α→Rat) (xs : List α) :=
  total (fun i => total (F i) xs) xs

private theorem planeExt {F G : α→α→Rat} (xs : List α) (h : ∀i j, F i j=G i j) :
    plane F xs=plane G xs := ext xs (fun i => ext xs (h i))

private theorem planeMono {F G : α→α→Rat} (xs : List α)
    (h : ∀i∈xs, ∀j∈xs, F i j ≤ G i j) : plane F xs≤plane G xs :=
  mono xs (fun i hi => mono xs (h i hi))

private theorem planeAdd (F G : α→α→Rat) (xs : List α) :
    plane (fun i j => F i j+G i j) xs=plane F xs+plane G xs := by
  unfold plane
  calc
    _ = total (fun i => total (F i) xs + total (G i) xs) xs := ext xs (fun i => add (F i) (G i) xs)
    _ = _ := add _ _ _

private theorem planeScale (c : Rat) (F : α→α→Rat) (xs : List α) :
    plane (fun i j => c*F i j) xs=c*plane F xs := by
  unfold plane
  calc
    _ = total (fun i => c*total (F i) xs) xs := ext xs (fun i => scale c (F i) xs)
    _ = _ := scale _ _ _

/-- With K_ij including the two spectral weights, any nonnegative
symmetric finite energy window with row sums ≤ q*w_i has this bound.
No independence or equal weights are assumed. -/
theorem localizedEnergyWindow (K : α→α→Rat) (f w : α→Rat) (q : Rat)
    (xs : List α) (symm : ∀i j, K i j=K j i)
    (pos : ∀i∈xs, ∀j∈xs, 0≤K i j)
    (rows : ∀i∈xs, total (K i) xs≤q*w i) :
    plane (fun i j => K i j*(f i)*(f j)) xs ≤
      q*total (fun i => w i*(f i)^2) xs := by
  let A := fun i j => (f i)^2*K i j
  let B := fun i j => (f j)^2*K i j
  let C := fun i j => K i j*(f i)*(f j)
  have hpoint : ∀i∈xs, ∀j∈xs, 2*C i j≤A i j+B i j := by
    intro i hi j hj
    have hs : 0≤(f i-f j)^2 := Lean.Grind.OrderedRing.sq_nonneg
    have hp := Lean.Grind.OrderedRing.mul_nonneg (pos i hi j hj) hs
    dsimp [A,B,C]; grind
  have htwo := planeMono xs hpoint
  rw [planeScale,planeAdd] at htwo
  have heq : plane B xs=plane A xs := by
    unfold plane
    rw [swap]
    apply ext xs; intro i
    apply ext xs; intro j
    dsimp [A,B]; rw [symm j i]
  have hr : plane A xs≤ q*total (fun i=>w i*(f i)^2) xs := by
    unfold plane
    rw [← scale]
    apply mono xs; intro i hi
    dsimp only [A]; rw [scale]
    have hs : 0≤(f i)^2 := Lean.Grind.OrderedRing.sq_nonneg
    have hp := Lean.Grind.OrderedRing.mul_nonneg hs
      (show 0≤q*w i-total (K i) xs by grind [rows i hi])
    grind
  rw [heq] at htwo
  change plane C xs ≤ _
  grind

end LQG.Canonical.CubicDustFiniteVolumeDwell
