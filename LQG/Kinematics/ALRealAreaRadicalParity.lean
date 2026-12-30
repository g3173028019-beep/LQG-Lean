import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic
/-! Exact radical sums have an intrinsic mod-two value. No
linear-independence postulate for squarefree radicals is needed:
after squaring, the difference of integer radicand sums is twice
a rational algebraic integer. Ordinary pinned Mathlib target. -/
noncomputable section
namespace LQG.Kinematics.RealAreaParity
def rootSum : List ℕ → ℝ
 | []=>0
 | n::xs=>Real.sqrt n+rootSum xs
def pairs : List ℕ → ℝ
 | []=>0
 | n::xs=>Real.sqrt n*rootSum xs+pairs xs
theorem intRoot (n:ℕ): IsIntegral ℤ (Real.sqrt n):=by
 apply IsIntegral.of_pow (n:=2) (by decide)
 rw [Real.sq_sqrt (Nat.cast_nonneg n)]
 exact isIntegral_natCast n
theorem intSum (xs:List ℕ):IsIntegral ℤ (rootSum xs):=by
 induction xs with
 | nil=>exact isIntegral_zero
 | cons a xs ih=>exact (intRoot a).add ih
theorem intPairs (xs:List ℕ):IsIntegral ℤ (pairs xs):=by
 induction xs with
 | nil=>exact isIntegral_zero
 | cons a xs ih=>exact ((intRoot a).mul (intSum xs)).add ih
theorem sq_sum (xs:List ℕ):rootSum xs^2=(xs.sum:ℝ)+2*pairs xs:=by
 induction xs with
 | nil=>simp [rootSum,pairs]
 | cons a xs ih=>
   simp only [rootSum,pairs,List.sum_cons,Nat.cast_add]
   nlinarith only [ih,Real.sq_sqrt (Nat.cast_nonneg (R:=ℝ) a)]
theorem equality_forces_parity (xs ys:List ℕ)(h:rootSum xs=rootSum ys):
 xs.sum % 2 = ys.sum % 2:=by
 have delta:(xs.sum:ℝ)-(ys.sum:ℝ)=2*(pairs ys-pairs xs):=by
  have u:=sq_sum xs;have v:=sq_sum ys;rw [h] at u;linarith
 have hi:= (intPairs ys).sub (intPairs xs)
 have rat:pairs ys-pairs xs ∈ Set.range (Rat.cast:ℚ→ℝ):=by
  refine ⟨((xs.sum:ℚ)-(ys.sum:ℚ))/2,?_⟩
  push_cast;linarith
 obtain ⟨k,hk⟩:=hi.mem_range_ratCast_iff.mp rat
 have re:(xs.sum:ℝ)-(ys.sum:ℝ)=2*(k:ℝ):=by rw [hk];exact delta
 have z:(xs.sum:ℤ)-(ys.sum:ℤ)=2*k:=by exact_mod_cast re
 omega
def puncture (n:ℕ):ℕ:=n*(n+2)
theorem transverse_sum (ns:List ℕ):
 (ns.map puncture).sum%2=ns.sum%2:=by
 induction ns with
 | nil=>rfl
 | cons n ns ih=>
  have sq:puncture n%2=n%2:=by
   unfold puncture;rw [Nat.mul_mod]
   have hn : n%2=0 ∨ n%2=1 := by omega
   have hn' : (n+2)%2=n%2 := by omega
   rcases hn with h|h <;> simp [hn',h]
  change (puncture n+(ns.map puncture).sum)%2=(n+ns.sum)%2
  omega
theorem same_transverse_area_same_enclosed_charge (ns ms:List ℕ)
 (h:rootSum (ns.map puncture)=rootSum (ms.map puncture)):
 ns.sum%2=ms.sum%2:=by
 simpa only [transverse_sum] using equality_forces_parity _ _ h
end LQG.Kinematics.RealAreaParity
