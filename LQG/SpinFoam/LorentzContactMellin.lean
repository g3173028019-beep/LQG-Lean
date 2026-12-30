import Std
namespace LQG.SpinFoam.LorentzContactMellin
theorem convergenceMargin (n m s : Nat) (hn : 3 ≤ n) (h : 2*m ≤ s) : 2*(2+m) < 2*n+s := by omega
theorem fusionMargin (a b c d e tail : Nat) (h : a ≤ b) (hb : 0 < b) (hc : b ≤ c) (hd : b ≤ d) (he : b ≤ e) : 2*(a+b) < a+b+c+d+e+tail := by omega
theorem mellinRows (a b c d p q : Int) :
  let x := a+b+c-d-2*p-2*q
  let y := a-b-c+d+2*q
  let z := -a+b-c+d+2*p
  let w := 2*c-2*p-2*q
  x+2*p+y=2*a ∧ x+2*q+z=2*b ∧ 2*p+2*q+w=2*c ∧ y+z+w=2*d := by dsimp; omega
theorem mellinUnique (a b c d p q x y z w : Int)
    (ha : x+2*p+y=2*a) (hb : x+2*q+z=2*b) (hc : 2*p+2*q+w=2*c) (hd : y+z+w=2*d) :
    x=a+b+c-d-2*p-2*q ∧ y=a-b-c+d+2*q ∧ z= -a+b-c+d+2*p ∧ w=2*c-2*p-2*q := by omega
#print axioms convergenceMargin
#print axioms mellinUnique
end LQG.SpinFoam.LorentzContactMellin
