import LQG.Kinematics.KSQSDImmirziMoment

/-! Finite formal jet guards used before taking any tagged-depth limit.
A chronological simplex word with powers p_i has time degree k+Σp_i;
rescaling the k control monomials restores the homogeneous word degree.
The zero grid lemma is for a polynomial in any finite number of variables. -/

namespace LQG.Kinematics.KSQSDUniformEarlyExterior
open Lean.Grind

/-- An H insertion has time monomial degree zero, just like a constant
V insertion. The latter distinction belongs to the matrix coefficient. -/
def timeDegree : List Nat → Nat
  | [] => 0
  | a::p => a+1+timeDegree p

theorem word_degree (p : List Nat) : timeDegree p=p.length+p.sum := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [timeDegree, List.sum_cons, ih]; omega

theorem rescaled_time (t : Rat) (p : List Nat) :
    t^(timeDegree p)=t^p.length*t^p.sum := by
  rw [word_degree, Semiring.pow_add]

theorem sum_bound (p : List Nat) (D : Nat) (h : ∀ a∈p,a≤D) :
    p.sum≤p.length*D := by
  induction p with
  | nil => simp
  | cons a p ih =>
    have he := h a (by simp)
    have hr := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/- Tensor-product grid identity for a multivariate polynomial
represented by its function. Coordinate degree is expressed by existence
of an ordinary coefficient list on every coordinate section. -/
section Grid
variable {F : Type} [Field F]

def CoordPoly (points : List F) : Nat → (List F → F) → Prop
  | 0, _ => True
  | m+1, f =>
    (∀ xs, xs.length=m → ∃ p : List F, p.length≤points.length ∧
      ∀ z, f (z::xs)=KSQSDImmirziMoment.ev p z) ∧
    ∀ z, CoordPoly points m (fun xs => f (z::xs))

theorem tensor_grid (points : List F) (hd : points.Nodup)
    (m : Nat) (f : List F → F) (hc : CoordPoly points m f)
    (h : ∀ xs, xs.length=m → (∀ z∈xs,z∈points) → f xs=0) :
    ∀ ys, ys.length=m → f ys=0 := by
  induction m generalizing f with
  | zero =>
    intro ys hy; have hv:=List.length_eq_zero_iff.mp hy; subst ys
    exact h [] rfl (by simp)
  | succ m ih =>
    intro ys hy
    cases ys with
    | nil => simp at hy
    | cons z xs =>
      have hl : xs.length=m := by simpa using hy
      obtain ⟨p,hp,he⟩ := hc.1 xs hl
      have each (w:F) (hw:w∈points) : f (w::xs)=0 := by
        apply ih (fun us => f (w::us)) (hc.2 w) _ xs hl
        intro as ha hall
        apply h (w::as) (by simp [ha])
        intro b hb
        rcases List.mem_cons.mp hb with hbw | hba
        · simpa [hbw] using hw
        · exact hall b hba
      rw [he z]
      apply Classical.byContradiction
      intro hn
      have hr (w:F) (hw:w∈points) : KSQSDImmirziMoment.ev p w=0 := by
        rw [←he]; exact each w hw
      have hlt:=KSQSDImmirziMoment.roots_lt points p z hn hd hr
      omega
end Grid

/-- Uniform noncancellation budget after division by the first
nonzero time power (the coefficient phase is chosen once). -/
theorem remainder_margin (a err t : Rat) (ha : 0<a)
    (h : 2*err*t≤a) : 0<a/2 ∧ a/2≤a-err*t := by grind

#print axioms tensor_grid
#print axioms rescaled_time
end LQG.Kinematics.KSQSDUniformEarlyExterior
