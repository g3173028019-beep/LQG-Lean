import Std

namespace LQG.Canonical.ImprovedDustRationalTowerDynamics

/-- Two positive rational-area inputs (areas 1,4) have volumes 1,8.
If their shifted squared volumes are rational, subtracting these
two equations forces the shift itself to be rational. -/
theorem firstTwoNormalizations (t : Rat) :
    (8+t)^2-(1+t)^2=63+14*t := by grind

/-- Pair (u,v) denotes u+v√2; after normalization the third area is
2, with starting volume 2√2. Its square gains irrational coefficient
4t unless the putative uniform volume translation is zero. -/
def square2 (z : Rat × Rat) : Rat × Rat :=
  (z.1^2+2*z.2^2,2*z.1*z.2)

theorem thirdObstruction (t : Rat) (h : (square2 (t,2)).2=0) : t=0 := by
  simp only [square2] at h
  grind

/-- The polynomial-ket normalization √k |k> removes Jacobi square
roots. On integer k≥1 the physical positive ladder has e₀=0; its
zero coefficient makes the half-line recurrence compatible. -/
abbrev S := Rat → Rat
def vol (f : S) (k : Rat) := k*f k
def up (f : S) (k : Rat) := k*f (k-1)
def down (f : S) (k : Rat) := k*f (k+1)
def energy4 (f : S) (k : Rat) := 2*vol f k-up f k-down f k
def current (f : S) (k : Rat) := up f k-down f k

theorem jacobiLie (f : S) (k : Rat) :
    up (down f) k-down (up f) k = -2*vol f k := by
  unfold up down vol
  have h : k-1+1=k := by grind
  have h' : k+1-1=k := by grind
  dsimp; rw [h,h']; grind

theorem firstCommutator (f : S) (k : Rat) :
    energy4 (vol f) k-vol (energy4 f) k=current f k := by
  unfold energy4 current vol up down
  grind

theorem secondCommutator (f : S) (k : Rat) :
    energy4 (current f) k-current (energy4 f) k = -2*energy4 f k := by
  unfold energy4 current vol up down
  have h : k-1+1=k := by grind
  have h' : k+1-1=k := by grind
  dsimp; rw [h,h']; grind

/-- Original normalization: exact Heisenberg acceleration leads to
12κH t²=4κM_dust t² since the improved reduced H equals M_dust/3.
The states approaching opposite maximal speeds split by one full
initial volume at τ/(β√Δ)=1/16. -/
theorem equalEnergyVolumePair :
    (1:Rat)-8*(1/16)+32*(1/16)^2=5/8 ∧
    (1:Rat)+8*(1/16)+32*(1/16)^2=13/8 := by decide +kernel

end LQG.Canonical.ImprovedDustRationalTowerDynamics
