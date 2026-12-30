import Std
/-! Actual finite SU(2) singlet trace on the exact 8√3 area line.
The spectrum-times-probability and entropy asymptotics are analytical;
this leaf verifies the line's ordinary fusion dimensions, as opposed
to counting configurations as one each. -/
namespace LQG.Phenomenology.HorizonSharpAreaMultiplicity
open Std Lean.Grind
def legal (a b c:Nat) : Bool :=
  decide (a≤b+c ∧ b≤a+c ∧ c≤a+b ∧ (a+b-c)%2=0)
def count (a:Nat) : List Nat → Nat
  | [] => if a=0 then 1 else 0
  | j::v => ((List.range (a+j+1)).map
              (fun c => if legal a j c then count c v else 0)).sum

theorem eight_half : count 0 [1,1,1,1,1,1,1,1]=14 := by decide
theorem big_cup : count 0 [6,6]=1 := by decide
theorem failed_closures :
    count 0 [6,1,1,1,1]=0 ∧ count 0 [1,6,1,1,1]=0 ∧
    count 0 [1,1,6,1,1]=0 ∧ count 0 [1,1,1,6,1]=0 ∧ count 0 [1,1,1,1,6]=0 := by decide
theorem complete_choices (n m:Nat) (h:n+4*m=8) :
    (n=8 ∧ m=0) ∨ (n=4 ∧ m=1) ∨ (n=0 ∧ m=2) := by omega
theorem line_dim : count 0 [1,1,1,1,1,1,1,1]+count 0 [6,6]=15 := by
  rw [eight_half,big_cup]
def second (a:Int):Int:=2*a*(a+2)
theorem repeated_casimir (a:Int) :
    second a*(second a+2)=(2*(a+1))^2*a*(a+2) := by dsimp [second];grind
theorem ordered_second (a b:Int) :
    second b-second a=2*(b-a)*(a+b+2) := by dsimp [second];grind
end LQG.Phenomenology.HorizonSharpAreaMultiplicity
#print axioms LQG.Phenomenology.HorizonSharpAreaMultiplicity.line_dim
