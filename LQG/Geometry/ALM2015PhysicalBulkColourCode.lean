import Lean
/-! CP14. Combinatorial and spectral certificates for a chain of genuine
eight-star ALM inserts, with exactly conserved ordinary-link colours.
The all-lapse point kernels and graph-averaging argument are in the
companion note; this file is not a formalization of their analytic parts. -/
namespace LQG.Geometry.ALM2015PhysicalBulkColourCode

/-- Internal nonloop skeleton of a CP13 gadget, relabelled 10..17 as 0..7.
The two external ports are at 0 and 3. -/
def inside : Nat → List Nat
  | 0 => [4,5,6]
  | 1 => [2,3,5,7]
  | 2 => [1,5,6,7]
  | 3 => [1,6,7]
  | 4 => [0,5,6,7]
  | 5 => [0,1,2,4]
  | 6 => [0,2,3,4]
  | 7 => [1,2,3,4]
  | _ => []

def ring : List Nat := [0,4,6,2,7,3,1,5,0]
def lowPath : List Nat := [0,6,3]
def lowCycle : List Nat := [1,2,5,4,7,1]
def consecutive (xs : List Nat) := xs.zip xs.tail
def onPath (xs : List Nat) (i j : Nat) : Bool :=
  (consecutive xs).contains (i,j) || (consecutive xs).contains (j,i)
def isPort (i : Nat) : Bool := i==0 || i==3

/-- No anonymous auxiliary edges: the eight macro links form exactly one
cycle, and the remaining internal edges *are* the three-site route and
the five-site closed component. Every ordinary ray degree is four once
the terminal edge is attached at each port. -/
theorem actualSplit : (List.range 8).all (fun i =>
    (List.range 8).all (fun j =>
      ((inside i).contains j ==
        (onPath ring i j || onPath lowPath i j || onPath lowCycle i j)) &&
      !(onPath ring i j && (onPath lowPath i j || onPath lowCycle i j))) &&
    decide ((inside i).Nodup) &&
    (((inside i).length + (if isPort i then 1 else 0)) == 4) &&
    (((inside i).filter (onPath ring i)).length == 2)) = true := by decide

/-- Oriented positions in the contracted path: 0,cell 1,...,cell N,N+1.
Any adjacency-preserving bijection fixing the exterior end has to fix
the distance of every cell from it (a combinatorial, not metric marking).
Here the preserved-distance consequence is certified for all lengths. -/
theorem quotientPosition (N : Nat) (f : Nat → Nat) (hz : f 0=0)
    (inj : ∀ i j, i≤N → j≤N → f i=f j → i=j)
    (step : ∀ i, i<N → f (i+1)=f i+1 ∨ f i=f (i+1)+1)
    (i : Nat) (hi : i≤N) : f i=i := by
  have hist : ∀ n, n≤N → ∀ j, j≤n → f j=j := by
    intro n
    induction n with
    | zero =>
      intro _ j hj
      have e : j=0 := by omega
      simpa [e] using hz
    | succ n ih =>
      intro hN j hj
      by_cases small : j≤n
      · exact ih (by omega) j small
      · have ej : j=n+1 := by omega
        subst j
        have hn := ih (by omega) n (by omega)
        rcases step n (by omega) with h|h
        · omega
        · cases n with
          | zero => omega
          | succ t =>
            have ht := ih (by omega) t (by omega)
            have hpre : f (t+1)=f (t+2)+1 := h
            have hmid : f (t+1)=t+1 := hn
            have eq : f (t+2)=f t := by omega
            have bad := inj (t+2) t (by omega) (by omega) eq
            omega
  exact hist i hi i (by omega)

/-- Each bit chooses AB or BA. Constant composition gives an explicit
exponential lower bound, without relying on unproved asymptotic counting. -/
def word : List Bool → List Bool
  | [] => []
  | b::bs => b :: (!b) :: word bs

def decode : List Bool → List Bool
  | x::_::xs => x::decode xs
  | _ => []

theorem decodeWord (bs : List Bool) : decode (word bs)=bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [word,decode,ih]

theorem wordInj (bs cs : List Bool) (h:word bs=word cs) : bs=cs := by
  simpa only [decodeWord] using congrArg decode h

def countA : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+countA bs

theorem equalComposition (bs : List Bool) :
    (word bs).length=2*bs.length ∧ countA (word bs)=bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    obtain ⟨hl,hc⟩ := ih
    cases b <;> simp [word,countA,hl,hc] <;> omega

open Lean.Grind
section
variable {A : Type} [CommSemiring A]
/-- Arbitrary commuting scalar spectral weights; concretely these are
the two single-gadget characteristic functions, evaluated at the *same*
Fourier argument. Order independence applies at every argument, not just
to the first two volume moments. -/
def transform (u v : A) : List Bool → A
  | [] => 1
  | b::bs => (if b then u else v) * transform u v bs

theorem sameTransform (u v : A) (bs : List Bool) :
    transform u v (word bs) = (u*v)^bs.length := by
  induction bs with
  | nil => simp [word,transform,Semiring.pow_zero]
  | cons b bs ih =>
    cases b <;> simp only [word,transform,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,List.length_cons,ih]
      <;> grind [Semiring.pow_succ]
end

/-- Choosing sections by the smaller/larger actual spin area is unambiguous.
Four times the dimensionless true area squared is n(n+2) at doubled spin n. -/
theorem distinctRingArea (n m : Nat) (h:n<m) :
    n*(n+2)<m*(m+2) := by
  have h1 : n*(n+2)<m*(n+2) := Nat.mul_lt_mul_of_pos_right h (by omega)
  have h2 : m*(n+2)≤m*(m+2) := Nat.mul_le_mul_left m (by omega)
  omega

/-- A diagonal core-colour projection commutes term by term with the
finite graph action when nonzero amplitudes preserve the ordinary label:
no assumption of self-adjointness of the lowering constraint is used. -/
theorem conservedMatrixEntry (source target selected : Nat) (entry : Rat)
    (support : entry≠0 → source=target) :
    (if target=selected then entry else 0)=
    (if source=selected then entry else 0) := by
  by_cases h : entry=0
  · simp [h]
  · rw [support h]

/-- Exact characteristic polynomial of the threshold count of two
independent Bernoulli readings, the pair used in each word block. -/
theorem pairedThresholdWeight (p q z : Rat) :
    ((1-p)+p*z)*((1-q)+q*z) =
      (1-p)*(1-q)+(p*(1-q)+q*(1-p))*z+p*q*z^2 := by grind

/-- At fixed choices k_A,k_B, the total inserted volume has mean linear
and variance linear in the number of pairs. This is the cleared
Chebyshev expression controlling their same-law typical volume. -/
theorem pairRelativeNoise (m u v a b : Rat) :
    (m*(u+v))^2*(a+b)=m*(u+v)^2*(m*(a+b)) := by grind

#print axioms actualSplit
#print axioms quotientPosition
#print axioms wordInj
#print axioms equalComposition
#print axioms sameTransform
#print axioms distinctRingArea
#print axioms conservedMatrixEntry
end LQG.Geometry.ALM2015PhysicalBulkColourCode
