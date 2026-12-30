import Lean

/- Abstract iterated intertwining used in the actual Perron normalization
   of the cut-zero transfer; analytic positivity/HS domain proof separate. -/
namespace LQG.SpinFoam.CutZeroPerronChannel

def steps {A : Type} (f : A → A) : Nat → A → A
  | 0 => id
  | n+1 => fun x => f (steps f n x)

theorem exactIteration {A B : Type} (E : A → A) (S : B → B)
    (Gamma : A → B) (h : ∀ x, Gamma (E x)=S (Gamma x))
    (n : Nat) (x : A) :
    Gamma (steps E n x)=steps S n (Gamma x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [steps,h,ih]

#print axioms exactIteration
end LQG.SpinFoam.CutZeroPerronChannel
