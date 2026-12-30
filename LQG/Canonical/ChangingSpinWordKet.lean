import LQG.Canonical.ChangingSpinAllWordGreen
import LQG.Canonical.ChangingSpinConeWords
/-! Source translation between arbitrary finite cone matrix coordinates
and the normalized ordered graph kets themselves. Equal terminal spin is
not a criterion for equality of the sources in this computation. -/
namespace LQG.Canonical.AllWordGreen
open Lean.Grind Std ConePencil
variable {K:Type} [CommRing K]
theorem outward_ket (n:Nat)(s p:V n):unit (K:=K) n s p=if outward s=outward p then 1 else 0:=by
  induction s with
  | root=>cases p <;>simp [unit,spike,outward]
  | @child n b s ih=>
    cases p with
    | root=>simp [unit,spike,put,outward]
    | child a p=>
      by_cases h:a=b
      · subst a;simp [unit,put,outward,ih]
      · simp [unit,put,outward,ih,h,Ne.symm h]

theorem word_ket (n:Nat)(s p:V n):unit (K:=K) n s p=if word s=word p then 1 else 0:=by
  rw [outward_ket,reversed,reversed]
  have eq:((outward s).reverse=(outward p).reverse)↔outward s=outward p:=
    ⟨fun e=>by simpa only [List.reverse_reverse] using congrArg List.reverse e,
      fun e=>congrArg List.reverse e⟩
  simp only [eq]
#print axioms word_ket
end LQG.Canonical.AllWordGreen
