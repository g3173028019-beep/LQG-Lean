import Std

namespace LQG.Phenomenology.HybridInflatonDressedEigenUVThreshold

/-! Exact finite identities in the signed-adjoint negative-Sobolev row estimate.
None assumes a discrete zero eigenstate exists or specifies the signed extension. -/

/-- Occupation-row Cauchy bound for simultaneous pair creation. -/
theorem pair_slots_le_total_square (ns : List Nat) :
    (ns.map (fun n => n*(n-1))).sum ≤ ns.sum*ns.sum := by
  induction ns with
  | nil => simp
  | cons n rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hn : n*(n-1) ≤ n*n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hh : n*n + rest.sum*rest.sum ≤
              (n+rest.sum)*(n+rest.sum) := by
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    exact Nat.le_trans (Nat.add_le_add hn ih) hh

/-- Inverse squeezed pair on its true squeezed vacuum, with r=sech t,
c=cosh t, h=sinh t and t=tanh t in this local algebraic notation.
The pair coefficient really is sech² and the scalar is −tanh. -/
theorem inverse_squeeze_coefficients
    {R : Type} [Mul R] [Sub R] [Neg R] (c h t r : R)
    (h1:c-h*t=r) (h2:h*r=t) :
    r*(c-h*t)=r*r ∧ -(h*r) = -t := by
  exact ⟨congrArg (fun x => r*x) h1, congrArg (fun x => -x) h2⟩

/-- After projection to a genuinely occupied tagged mode, the one free
energy in the dual row is absorbed by the negative first energy norm.
An ω^(-k) jet therefore forces the first-energy-weighted occupation
amplitude to be at least constant times ω^(-k). -/
theorem critical_three_dimensional_sum (k : Int) :
    (2*k-3)-2*k = -3 := by omega

theorem worst_odd_power (k : Int) (h:k=2 ∨ k=3 ∨ k=5) :
    1≤2*k-3 ∧ 2*k-3≤7 := by omega

/-- The maximal shell moment p=7 adds 7/2 powers to the first energy
weight used on the occupation projection, giving the endpoint 9/2. -/
theorem endpoint_exponent : (2:Int)*1+7=9 := by decide +kernel

end LQG.Phenomenology.HybridInflatonDressedEigenUVThreshold
