import Std

namespace LQG.Canonical.CubicDustSpinCausalCost

/-- A second-order fractional-volume commutator has four useful bounds.
Combining them gives the PRODUCT of both small-parameter factors rather
than a nonintegrable single minimum in two dimensions. -/
theorem doubleScale {z a b : Rat} (a0 : 0≤a) (b0 : 0≤b)
    (u : z≤1) (v : z≤a) (w : z≤b) (p : z≤a*b) :
    z≤min 1 a * min 1 b := by
  by_cases ha : (1:Rat) ≤ a <;> by_cases hb : (1:Rat) ≤ b
  · change z ≤ (if 1 ≤ a then 1 else a)*(if 1 ≤ b then 1 else b)
    simp [ha,hb] <;> grind
  · change z ≤ (if 1 ≤ a then 1 else a)*(if 1 ≤ b then 1 else b)
    simp [ha,hb] <;> grind
  · change z ≤ (if 1 ≤ a then 1 else a)*(if 1 ≤ b then 1 else b)
    simp [ha,hb] <;> grind
  · change z ≤ (if 1 ≤ a then 1 else a)*(if 1 ≤ b then 1 else b)
    simp [ha,hb] <;> grind

/-- Absolute exponents of the real original H: two powers for each
nested K insertion and one for the rightmost volume commutator. -/
theorem originalWordPower (j : Rat) :
    (j^2*j^2*j)^2=j^10 := by grind

/-- The differential orders used inside the two Duhamel integrals.
Both local signed Q operators have scalar third-order principal symbol. -/
theorem commutatorOrders :
    3-1=2 ∧ 3+2-1=4 ∧ 2+2=4 := by decide

/-- A path of overlapping finite supports cannot connect a source
and a detector without at least the number of overlapping neighborhoods
required by their separation. This version handles nonuniform step lengths. -/
theorem pathRange (ls : List Nat) (radius : Nat) (h : ∀ k∈ls,k≤radius) :
    ls.sum≤radius*ls.length := by
  induction ls with
  | nil => simp
  | cons k ks ih =>
    have hk : k≤radius := h k (by simp)
    have ht : ∀ x∈ks,x≤radius := fun x hx => h x (by simp [hx])
    have bound := ih ht
    simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- If the full pulse yields a response larger than its spin-confined
upper bound, the sum of the two integrated off-cutoff generator norms
cannot vanish. This concerns amplitudes, not observed occupation counts. -/
theorem mustLeaveModel (signal lr sourceError referenceError : Rat)
    (hs : signal≤lr+2*sourceError+2*referenceError) :
    signal-lr≤2*(sourceError+referenceError) := by grind

/-- A cutoff product test is not an assumption that true excursions
are impossible: with zero off-cutoff amplitudes the two responses agree. -/
theorem noExcursion (signal lr a b : Rat) (ha : a=0) (hb : b=0)
    (hs : signal≤lr+2*a+2*b) : signal≤lr := by grind

end LQG.Canonical.CubicDustSpinCausalCost
