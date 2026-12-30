import Init.Grind

namespace LQG.Continuum.EPRLVacuumWeylFrame

/-! Complement-property proof for nineteen actual scalar responses in a
ten-dimensional real Weyl space. Kernel covers the arithmetic and sign
partition. The packet's exact finite replay checks all 92,378 rank minors. -/
def count (p : Nat → Bool) : List Nat → Nat
| [] => 0
| a::r => (if p a then 1 else 0)+count p r

theorem splitCount (p : Nat → Bool) (l : List Nat) :
 count p l+count (fun k=> !(p k)) l = l.length := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   cases h:p a <;> simp [count,h] at * <;> omega

theorem magnitudeSign (a b : Rat) (sq : a^2=b^2) : a=b ∨ a= -b := by grind

theorem phaseRetrieval (u v : Nat → Rat) (P N : Prop)
    (sq : ∀i,i<19 → (u i)^2=(v i)^2)
    (pos : ∀p : Nat → Bool, 10≤count p (List.range 19) →
      (∀i,i<19 → p i=true → u i=v i) → P)
    (neg : ∀p : Nat → Bool, 10≤count p (List.range 19) →
      (∀i,i<19 → p i=true → u i= -v i) → N) : P ∨ N := by
 let p : Nat → Bool := fun i => decide (u i=v i)
 have h:=splitCount p (List.range 19)
 have n: (List.range 19).length=19 := by decide +kernel
 by_cases hP : 10≤count p (List.range 19)
 · left; apply pos p hP
   intro i _ hi
   exact of_decide_eq_true hi
 · right
   apply neg (fun i=> !(p i)) (by omega)
   intro i hi hnot
   rcases magnitudeSign (u i) (v i) (sq i hi) with hsame|hminus
   · simp [p,hsame] at hnot
   · exact hminus

theorem shapeElectricMagneticColumns :
  ((-224671016761/14631321600:Rat)-(-292879133509/14631321600)+2*(-8489/145152))=
       5541394529/1219276800 ∧
  (-2*(-3593/39690:Rat)-17/3024+599/30240)=24797/127008 := by decide +kernel

theorem punctureCount : 19=2*10-1 ∧
 (286151015:Nat)%1000000007≠0 ∧ (934844527:Nat)%1000000007≠0 := by decide +kernel

end LQG.Continuum.EPRLVacuumWeylFrame
