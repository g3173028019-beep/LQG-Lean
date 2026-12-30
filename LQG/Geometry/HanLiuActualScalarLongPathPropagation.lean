import LQG.Geometry.HanLiuActualNonuniformScalarAllModeEnergy

/-! Alternating genuine scalar lattice kinetic/stiffness
propagation. Each B factor moves at most one axial site; the
kinetic step preserves vertex, so from initial momentum to
late scalar configuration at axial distance d the earliest
possible term has 2d+1 factors. This is a statement about the
actual scalar-zero principal tangent, not fixed-h full Taylor. -/
namespace LQG.Geometry.HanLiuActualScalarLongPathPropagation
open Lean.Grind

def axialDisplacement : List Int → Int
  | [] => 0
  | a :: as => a+axialDisplacement as

theorem pathAxialRange (xs : List Int)
    (h : ∀ x ∈ xs, -1 ≤ x ∧ x ≤ 1) :
    -(xs.length : Int)≤axialDisplacement xs ∧
       axialDisplacement xs ≤ (xs.length : Int) := by
  induction xs with
  | nil => simp [axialDisplacement]
  | cons a as ih =>
    have ha := h a (by simp)
    have hs : ∀ z ∈ as, -1≤z ∧ z≤1 := by
      intro z hz
      exact h z (by simp [hz])
    obtain ⟨hl,hu⟩ := ih hs
    simp only [axialDisplacement, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    omega

theorem earliestAlternating (d b a : Nat)
    (hb : d≤b) (ha : a=b+1) : 2*d+1≤a+b := by omega

theorem earliestExactCounts (d b a : Nat)
    (hb : d≤b) (ha : a=b+1) (h : a+b=2*d+1) :
    a=d+1 ∧ b=d := by omega

theorem noEarlierPath (d b a : Nat)
    (ha : a=b+1) (short : a+b<2*d+1) : b<d := by omega

theorem periodicAxialNoShortcut (N d hops : Nat) (w : Int)
    (hN : 2*d<N) (hshort : hops<d)
    (hl : -(hops : Int)≤(d : Int)+(N : Int)*w)
    (hu : (d : Int)+(N : Int)*w≤(hops : Int)) : False := by
  by_cases hw : 0≤w
  · have hk : 0≤(N : Int)*w := Int.mul_nonneg (by omega) hw
    omega
  · have hw' : w≤ -1 := by omega
    have hk := Int.mul_le_mul_of_nonneg_left hw' (by omega : 0≤(N : Int))
    have he : (N : Int)*(-1)=-(N : Int) := by omega
    rw [he] at hk
    omega

/-- On the genuine homogeneous isotropic axial chain each
offdiagonal stiffness is negative; the Hamiltonian force
therefore gives a positive per-hop factor. -/
theorem positiveHop (A B : Rat) (ha : 0<A) (hb : B<0) :
    0< -A*B := by
  have h := Rat.mul_pos ha (show 0< -B by grind)
  grind

theorem positivePathProduct (A : Rat) (weights : List Rat)
    (ha : 0<A) (hw : ∀ w ∈ weights, 0<w) :
    0< A*weights.prod := by
  induction weights with
  | nil => simpa using ha
  | cons w ws ih =>
    have hpos := hw w (by simp)
    have htail : ∀ u ∈ ws, 0<u := by
      intro u hu
      exact hw u (by simp [hu])
    have h := Rat.mul_pos hpos (ih htail)
    simp only [List.prod_cons]
    grind

theorem normalizedClockScaling (h r A μ : Rat)
    (hr : r≠0) (hm : μ≠0) :
    (r*h)/(r*μ)*A = h/μ*A := by grind

end LQG.Geometry.HanLiuActualScalarLongPathPropagation
