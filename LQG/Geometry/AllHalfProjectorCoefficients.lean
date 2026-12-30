import Std
/-! For 2n spins one half, a weight-zero magnetic word is an n-subset.
The singlet-projector entry for words A,B depends only on ℓ=|A∩B|.
This file proves the exact signed factorial coefficients and both
cancellations, entirely over integers; (n+1)! clears denominators. -/
namespace LQG.Geometry.AllHalfProjectorCoefficients

def fac : Nat → Int
  | 0 => 1
  | k+1 => (k+1:Int)*fac k
def sfac : Nat → Int
  | 0 => 1
  | k+1 => -(k+1:Int)*sfac k
def coeff (n l:Nat) : Int := fac l * sfac (n-l)

theorem fac_pos (n:Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [fac]
    exact Int.mul_pos (by omega) ih

theorem sfac_sign (n:Nat) : sfac n=(-1:Int)^n*fac n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sfac,fac,ih,Int.pow_succ]
    grind

theorem explicit (n l:Nat) :
    coeff n l=(-1:Int)^(n-l)*fac l*fac (n-l) := by
  rw [coeff,sfac_sign];grind

theorem diagonal (n:Nat) : coeff n n=fac n := by simp [coeff,sfac]

/-- Cancellation on adjoining one slot. For the negative factorial this
is a single exact identity with no division or parity cases. -/
theorem next {n l:Nat} (h:l<n) :
    ((n-l:Nat):Int)*coeff n (l+1)= -(l+1:Int)*coeff n l := by
  let d:=n-(l+1)
  have hD:n-l=d+1 := by omega
  change (↑(n-l):Int)*(fac (l+1)*sfac d)= -(l+1:Int)*(fac l*sfac (n-l))
  rw [hD,fac,sfac]
  push_cast
  grind

/-- If A,B both have weight n, adding one occupied bit to B has two
types: n−ℓ choices originally in A and ℓ choices outside A. -/
theorem all_completions {n l:Nat} (h:l≤n) :
    coeff n l+((n-l:Nat):Int)*coeff n (l+1)+(l:Int)*coeff n l=
    if l=n then fac (n+1) else 0 := by
  by_cases hD:l=n
  · subst l;simp [diagonal,fac];grind
  · rw [if_neg hD,next (by omega)]
    grind

/-- For a word of weight n+1 the shared occupied bit can be removed in ℓ
ways, and the other occupied bit in n+1−ℓ ways. Their total is zero. -/
theorem all_removals {n l:Nat} (h0:0<l) (h:l≤n) :
    (l:Int)*coeff n (l-1)+((n+1-l:Nat):Int)*coeff n l=0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:l≠0)
  have hh:=next (n:=n) (l:=k) (by omega)
  have hn:n+1-(k+1)=n-k := by omega
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one] at *
  rw [hn,hh]
  grind

#print axioms explicit
#print axioms all_completions
#print axioms all_removals
end LQG.Geometry.AllHalfProjectorCoefficients
