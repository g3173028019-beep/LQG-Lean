import LQG.Geometry.SchwingerPairHighest
namespace LQG.Geometry.CubicVolumeKrylov
open Lean.Grind LQG.Geometry.SchwingerPairHighest
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast
theorem oppositeStep (a b r : Nat) (x y z w : R) :
 firstRaise a b (r+1) x y z w - secondRaise a b (r+1) x y z w =
 -2*((r:R)+1)*highest (a+1) (b+1) r x y z w := by
 have p := raising a b r x y z w
 grind
def det (x y z a b c i j k : R) : R := x*(b*k-c*j)-y*(a*k-c*i)+z*(a*j-b*i)
theorem nullTest (u : R) (h:u*u= -1) :
 1+u*u=0 ∧ det 1 u 0 1 0 u 0 1 u=1-u := by dsimp [det];grind
-- An arbitrary triangular group of magnetic test functionals certifies
-- independence (not an assumption of a full eigenbasis or a 1D Jacobi block).
def rows (coeff : Nat → R) (test : Nat → Nat → R) (i : Nat) : Nat → R
 | 0 => 0
 | k+1 => rows coeff test i k + coeff k*test i k
theorem vanish (coeff : Nat→R) (test : Nat→Nat→R) (i n:Nat)
 (zero : ∀ k, k<i → test i k=0) (h:n≤i) : rows coeff test i n=0 := by
 induction n with
 | zero => rfl
 | succ n ih =>
   change rows coeff test i n+coeff n*test i n=0
   rw [ih (by omega),zero n (by omega)];grind
theorem independence (coeff : Nat→R) (test : Nat→Nat→R)
 (zero : ∀ i k,k<i → test i k=0)
 (nonzero : ∀ i x, x*test i i=0 → x=0)
 (n:Nat) (van : ∀ i,i<n → rows coeff test i n=0) : ∀ k,k<n → coeff k=0 := by
 induction n with
 | zero => omega
 | succ n ih =>
   have e := van n (by omega)
   change rows coeff test n n+coeff n*test n n=0 at e
   rw [vanish coeff test n n (zero n) (by omega)] at e
   have cn : coeff n=0 := nonzero n _ (by grind)
   have sub : ∀ i, i<n → rows coeff test i n=0 := by
    intro i hi
    have q := van i (by omega)
    change rows coeff test i n + coeff n*test i n=0 at q
    rw [cn] at q;grind
   intro k hk
   by_cases eq:k=n
   · exact eq ▸ cn
   · exact ih sub k (by omega)
#print axioms oppositeStep
#print axioms independence
end LQG.Geometry.CubicVolumeKrylov
