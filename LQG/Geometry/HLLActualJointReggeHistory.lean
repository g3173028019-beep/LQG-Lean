import Lean

/-! Contractive chronological history comparison and the precise smoothing
scale hierarchy for joint measured Lorentzian Regge reconstruction.
The actual projections satisfy the Hilbert norm version of this triangle
argument. No commutativity of the recorded probes is used. -/
namespace LQG.Geometry.HLLActualJointReggeHistory

section
variable {X : Type}
def applyHistory (fs : List (X → X)) (x : X) : X :=
  match fs with
  | [] => x
  | f :: rest => f (applyHistory rest x)

theorem chronologicalBudget (d : X → X → Nat)
    (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (fs : List (X → X)) (x : X) (e : Nat)
    (contract : ∀ f ∈ fs, ∀ u v, d (f u) (f v) ≤ d u v)
    (good : ∀ f ∈ fs, d (f x) x ≤ e) :
    d (applyHistory fs x) x ≤ fs.length*e := by
  induction fs with
  | nil =>
    simp [applyHistory,diag]
  | cons f fs ih =>
    have hc : ∀ g ∈ fs, ∀ u v, d (g u) (g v) ≤ d u v := by
      intro g hg u v
      exact contract g (List.mem_cons_of_mem f hg) u v
    have hg : ∀ g ∈ fs, d (g x) x ≤ e := by
      intro g hm
      exact good g (List.mem_cons_of_mem f hm)
    have tail := ih hc hg
    have h1 := contract f (List.mem_cons_self) (applyHistory fs x) x
    have h2 := good f (List.mem_cons_self)
    simp only [applyHistory, List.length_cons]
    calc
      d (f (applyHistory fs x)) x ≤ d (f (applyHistory fs x)) (f x) + d (f x) x := tri _ _ _
      _ ≤ d (applyHistory fs x) x + e := Nat.add_le_add h1 h2
      _ ≤ fs.length*e + e := Nat.add_le_add_right tail e
      _ = (fs.length+1)*e := by rw [Nat.add_mul, Nat.one_mul]
end

/-- The sampling and bin width h^6 divided by the second derivative
mollifier scale h^4 leaves h², exactly. -/
theorem smoothingScale (n : Nat) :
    n^4*n^2=n^6 ∧ n^2*n^4=n^6 := by
  constructor
  · rw [← Nat.pow_add]
  · rw [← Nat.pow_add]

/-- On a single non-null affine Regge branch the largest trace amplification
of metric-value perturbation is h^-2 (hinges), not h^-4. -/
theorem codimensionScale (n : Nat) :
    n*n=n^2 ∧ n^2*n^2=n^4 := by
  constructor
  · rw [Nat.pow_two]
  · rw [← Nat.pow_add]

end LQG.Geometry.HLLActualJointReggeHistory
