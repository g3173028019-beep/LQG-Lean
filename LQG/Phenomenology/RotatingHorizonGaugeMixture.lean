import Std

/-! # Singlet mixture cut: an actual partial transpose, not a basis
The pure magnetic singlet is locally unitarily a d×d Bell projector.
The diagonal multiplicity and charge flags of a neutral microcanonical
horizon survive partial transpose, so the trace norm is the mean
edge dimension.  Below its finite matrix action is proved for every
index size. Collective versus independent local rotations are kept
distinct in horizon-mixed-cut.md. -/
namespace LQG.Phenomenology.RotatingHorizonGaugeMixture
open Lean.Grind Std
variable {R : Type} [Field R]

def tally {T:Type} (f:T→R) : List T→R
  | []=>0
  | t::ts=>f t+tally f ts

/-- Four-index Bell projector with Clebsch signs absorbed by the
unitary on the second factor. w=1/d in a normalized magnetic block. -/
def bell (w:R) (i j k l:Nat) : R := if i=j ∧ k=l then w else 0
def transpose₂ (f:Nat→Nat→Nat→Nat→R) (i j k l:Nat) := f i l k j

theorem transposed_kernel (w:R) (i j k l:Nat) :
    transpose₂ (bell w) i j k l = if i=l ∧ j=k then w else 0 := by
  simp [transpose₂,bell,eq_comm]

private theorem singleton_sum (n a:Nat) (f:Nat→R) :
    tally (fun j=>if j=a then f j else 0) (List.range n)=if a<n then f a else 0 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have ap : ∀ (xs ys:List Nat) (g:Nat→R), tally g (xs++ys)=tally g xs+tally g ys := by
      intro xs ys g
      induction xs with
      | nil => simp [tally] <;> grind
      | cons x xs it => simp [tally,it] <;> grind
    rw [List.range_succ,ap,ih]
    simp [tally];split <;> split <;> split <;> grind

def applyMatrix (n:Nat) (A:Nat→Nat→Nat→Nat→R) (f:Nat→Nat→R) (i j:Nat) :=
  tally (fun k=>tally (fun l=>A i j k l*f k l) (List.range n)) (List.range n)

/-- Full d²-dimensional matrix action, including off-diagonal entries:
the transposed Bell projector is the swap divided by d. -/
theorem apply_swap (n i j:Nat) (hi:i<n) (hj:j<n) (w:R) (f:Nat→Nat→R) :
    applyMatrix n (transpose₂ (bell w)) f i j=w*f j i := by
  unfold applyMatrix
  have row (k:Nat) :
      tally (fun l=>transpose₂ (bell w) i j k l*f k l) (List.range n)=
        if k=j then w*f k i else 0 := by
    by_cases eq:k=j
    · have map : (fun l=>transpose₂ (bell w) i j k l*f k l)=
            (fun l=>if l=i then w*f k l else 0) := by
        funext l; simp [transposed_kernel, eq, eq_comm];split <;> grind
      rw [map,singleton_sum];simp [hi,eq]
    · have map : (fun l=>transpose₂ (bell w) i j k l*f k l)=
            (fun _=>0) := by
        funext l; simp [transposed_kernel,Ne.symm eq];grind
      rw [map]
      have zero (xs:List Nat) : tally (R:=R) (fun _=>0) xs=0 := by
        induction xs with
        | nil=>rfl
        | cons x xs h=>simp [tally,h] <;> grind
      simp [zero,eq]
  simp only [row]
  rw [singleton_sum]
  simp [hj]

theorem square_swap (n i j:Nat) (hi:i<n) (hj:j<n) (w:R) (f:Nat→Nat→R) :
    applyMatrix n (transpose₂ (bell w))
      (applyMatrix n (transpose₂ (bell w)) f) i j=w^2*f i j := by
  rw [apply_swap n i j hi hj, apply_swap n j i hj hi];grind

/-- In addition to d diagonal magnetic states there is exactly one
symmetric and one antisymmetric eigenvector for each unordered pair.
These dimensions add back to d². -/
theorem multiplicities (d:Nat) :
    d*(d+1)/2+d*(d-1)/2=d^2 ∧ d*(d+1)/2-d*(d-1)/2=d := by
  cases d with
  | zero=>decide
  | succ d=>
    have a:(d+1)*(d+2)=(d+1)*d+2*(d+1) := by grind
    have b:(d+1)*d%2=0 := by
      have h: d%2=0 ∨ d%2=1 := by omega
      rcases h with h|h <;> simp [Nat.mul_mod,Nat.add_mod,h]
    grind
end LQG.Phenomenology.RotatingHorizonGaugeMixture
#print axioms LQG.Phenomenology.RotatingHorizonGaugeMixture.apply_swap
#print axioms LQG.Phenomenology.RotatingHorizonGaugeMixture.square_swap
#print axioms LQG.Phenomenology.RotatingHorizonGaugeMixture.multiplicities
