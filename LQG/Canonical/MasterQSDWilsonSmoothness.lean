import Std
namespace LQG.Canonical.MasterQSDWilsonSmoothness
def stepEnergy (p : Rat) : List Rat → Rat
  | [] => p^2
  | x::xs => (x-p)^2 + stepEnergy x xs
def bulk (p : Rat) : List Rat → Rat
  | [] => 0
  | x::xs => x^2-p*x+bulk x xs
theorem jacobi (xs : List Rat) (p : Rat) : stepEnergy p xs=p^2+2*bulk p xs := by
  induction xs generalizing p with
  | nil => simp [stepEnergy,bulk] <;> grind
  | cons x xs ih => simp only [stepEnergy,bulk,ih]; grind
theorem fundamental (x y : Rat) : 2*(x^2+(y-x)^2)-y^2=(2*x-y)^2 := by grind
theorem anySpinInduction (n x y : Rat) : n*(n+1)*(y-x)^2+(n+1)*x^2-n*y^2=(n*y-(n+1)*x)^2 := by grind
theorem scalarHaar (u : Rat) : 1-(1-u)*(1+u)=u^2 := by grind
theorem gramGap (x a b c : Rat) : 12*(x^2+a^2+b^2+c^2)-(12*x^2+4*(a^2+b^2+c^2))=8*(a^2+b^2+c^2) := by grind
end LQG.Canonical.MasterQSDWilsonSmoothness
