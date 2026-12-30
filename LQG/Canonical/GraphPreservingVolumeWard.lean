import Std
namespace LQG.Canonical.GraphPreservingVolumeWard
inductive Word where
  | primitive
  | prod (a b : Word)
  | bracket (a b : Word)
def inverseH : Word → Nat
  | .primitive => 0
  | .prod a b => inverseH a+inverseH b
  | .bracket a b => inverseH a+inverseH b+1
def edge := Word.primitive
def vol := Word.primitive
def E := Word.bracket edge vol
def K := Word.bracket E vol
def Kedge := Word.bracket edge K
def L := Word.prod Kedge (.prod Kedge E)
def ward : Nat → Word → Word
  | 0,w => w
  | n+1,w => .bracket vol (ward n w)
theorem denominators : inverseH L=7 ∧ inverseH (ward 4 (.prod L L))=18 := by decide
def f (D u : Rat) := u*(1-D*u)
def f1 (D u v : Rat) := v*(1-2*D*u)
def f2 (D u v w : Rat) := 2*w*(1-2*D*u)-2*D*v^2
def f3 (D u v w : Rat) := -4*v*(1-2*D*u)-12*D*v*w
def f4 (D u v w : Rat) := -8*w*(1-2*D*u)+32*D*v^2-24*D*w^2
def sq4 (D u v w : Rat) := 2*f D u*f4 D u v w+8*f1 D u v*f3 D u v w+6*(f2 D u v w)^2
theorem density_split (g u v : Rat) (h : v^2=4*u*(1-u)) :
    g^2*u-(1+g^2)*(v^2/4) = -f (1+g^2) u := by rw [h]; unfold f; grind
theorem flat_jets (D : Rat) : f D 0=0 ∧ f1 D 0 0=0 ∧ f2 D 0 0 1=2 ∧ sq4 D 0 0 1=24 := by
  simp only [sq4,f,f1,f2,f3,f4]; grind
theorem second_normalization (k g a : Rat) : (-12*a)*(k*g*a)^2 = (k*g^2)*(-12*k*a^3) := by grind
theorem fourth_normalization (k g a : Rat) :
    432*a^2*(k*g*a)^4 = (16*27)*(k^2*g^4*a^3)*(k^2*a^3) := by grind
end LQG.Canonical.GraphPreservingVolumeWard
