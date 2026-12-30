import Std

/-! Exact graph-local operator cancellation and the explicit finite logical
entanglement witness for two originally stationary Wilson loops.
The proper-time spectral estimate is analytic; the complex 2×2 witness
and its perturbation budget are computed here without floating point. -/
namespace LQG.Canonical.CubicDustWilsonContactEntanglement

/-- Applied to the matrix Q on the ORIGINAL spin block tensored with
the auxiliary: the two signs give the same square and hence the same
spectral fourth root. f can be any matrix functional calculus. -/
theorem centeredSquare {α β : Type} (sq : α→α) (neg : α→α) (f : α→β)
    (same : ∀x, sq (neg x)=sq x) (x : α) : f (sq x)=f (sq (neg x)) := by rw [same]
/-- The coframe is the rightmost signed sum; all actions on its left
can be kept, not replaced by a c-number or an ordering change. -/
theorem rightmostCancellation {α : Type} (A B : α) (h : A=B)
    (wholeWord : α→Rat) : wholeWord A - wholeWord B=0 := by rw [h];grind

structure QI where
  re : Rat
  im : Rat
deriving DecidableEq
private def conj (z : QI) : QI := ⟨z.re,-z.im⟩
private def mul (z w : QI) : QI := ⟨z.re*w.re-z.im*w.im,z.re*w.im+z.im*w.re⟩
private def norm2 (z : QI) := z.re*z.re+z.im*z.im
/-- Exact amplitudes in the Hadamard basis of BOTH physical Wilson
qubits. M=(1,1;1,z)/2; normalization is not conditioned on success. -/
private def pp (z : QI) : QI := ⟨(3+z.re)/4,z.im/4⟩
private def pm (z : QI) : QI := ⟨(1-z.re)/4,-z.im/4⟩
private def mm (z : QI) : QI := ⟨(z.re-1)/4,z.im/4⟩
private def delta (z : QI) : QI := ⟨z.re-1,z.im⟩
/-- w=(|+->+i|-+>)/sqrt(2). In the partial transpose,
(+-, -+) is the original (++ , --) coherence; its imaginary sign
matters for positive clock orientation. -/
private def witness (z : QI) : Rat :=
  norm2 (pm z) - (mul (pp z) (conj (mm z))).im
theorem exactPartialTranspose (z : QI) :
    16*witness z=norm2 (delta z)+4*z.im := by
  cases z;unfold witness pp pm mm norm2 delta conj mul;grind
/-- Incoherent spectator or higher-spin noise, total weight
(1-|z|²)/4 at most, enters the bounded witness with norm 1/2. -/
theorem combinedBudget (a b y s u m w : Rat) (ha : 0≤a)
    (hr : a+b≤s*u*u) (hi : y≤ -m*u+s*u*u/2)
    (hw : 16*w≤a+4*y+2*b) : 4*w≤s*u*u-m*u := by grind
theorem timeChoice (s m u : Rat) (hu : 2*s*u=m) :
    16*s*(s*u*u-m*u) = -4*m*m := by grind
/-- The two spectral remainders share ONE cosine budget, rather than
independent worst cases. -/
theorem combinedCosine (z : QI) :
    norm2 (delta z)+(1-norm2 z)=2*(1-z.re) := by
  cases z;unfold norm2 delta;grind

end LQG.Canonical.CubicDustWilsonContactEntanglement
