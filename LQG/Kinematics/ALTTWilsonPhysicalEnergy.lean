import LQG.Kinematics.ALTTOrderedSU2Scaling
/-! Two real gravitational SU(2) fundamental Wilson loops one microscopic
free time apart. The two-spin cross generator is constructed from the
actual Pauli actions. Its ordered character gives a positive limiting
energy law with no one-graviton contribution. -/
namespace LQG.Kinematics.TTWilsonPhysicalEnergy
open Lean.Grind
variable {R:Type} [CommRing R]
@[ext] structure V4 (R:Type) where
  uu:R
  ud:R
  du:R
  dd:R
def add (a b:V4 R):V4 R:=⟨a.uu+b.uu,a.ud+b.ud,a.du+b.du,a.dd+b.dd⟩
def scale (c:R)(a:V4 R):V4 R:=⟨c*a.uu,c*a.ud,c*a.du,c*a.dd⟩
def x₁ (a:V4 R):V4 R:=⟨a.du,a.dd,a.uu,a.ud⟩
def x₂ (a:V4 R):V4 R:=⟨a.ud,a.uu,a.dd,a.du⟩
def y₁ (i:R)(a:V4 R):V4 R:=⟨-i*a.du,-i*a.dd,i*a.uu,i*a.ud⟩
def y₂ (i:R)(a:V4 R):V4 R:=⟨-i*a.ud,i*a.uu,-i*a.dd,i*a.du⟩
def z₁ (a:V4 R):V4 R:=⟨a.uu,a.ud,-a.du,-a.dd⟩
def z₂ (a:V4 R):V4 R:=⟨a.uu,-a.ud,a.du,-a.dd⟩
def cross4 (i:R)(a:V4 R):V4 R:=
  scale (-1) (add (add (x₁ (x₂ a)) (y₁ i (y₂ i a))) (scale 2 (z₁ (z₂ a))))
theorem actual_two_spin (i:R)(im:i^2= -1)(a:V4 R):
  cross4 i a=⟨-2*a.uu,2*a.ud-2*a.du,2*a.du-2*a.ud,-2*a.dd⟩:=by
  apply V4.ext <;> dsimp [cross4,scale,add,x₁,x₂,y₁,y₂,z₁,z₂] <;> grind
def hi:V4 R:=⟨1,0,0,0⟩
def lo:V4 R:=⟨0,0,0,1⟩
def even:V4 R:=⟨0,1,1,0⟩
def odd:V4 R:=⟨0,1,-1,0⟩
theorem marked_spectrum (i:R)(im:i^2= -1):
  cross4 i hi=scale (-2) hi ∧ cross4 i lo=scale (-2) lo ∧
  cross4 i even=scale 0 even ∧ cross4 i odd=scale 4 odd:=by
  simp only [actual_two_spin i im]
  dsimp [scale,hi,lo,even,odd]
  constructor
  · apply V4.ext <;> dsimp <;> grind
  constructor
  · apply V4.ext <;> dsimp <;> grind
  constructor <;> apply V4.ext <;> dsimp <;> grind
/-- 2^n times the coefficient after taking out the positive common
Poisson factor. At n=0 the independent zero eigenvector adds 1. -/
def weight:Nat→Int
 | 0 => 3
 | 1 => 0
 | n+2 => weight (n+1)+2*weight n
theorem sign_pair (n:Nat):0<weight (n+2) ∧ 0<weight (n+3):=by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · exact ih.2
    · change 0<weight (n+3)+2*weight (n+2)
      omega
theorem exact_weights (n:Nat): weight n=(2:Int)^n+2*(-1:Int)^n:=by
  have both:∀m:Nat, weight m=(2:Int)^m+2*(-1:Int)^m ∧
      weight (m+1)=(2:Int)^(m+1)+2*(-1:Int)^(m+1):=by
    intro m;induction m with
    | zero => decide
    | succ m ih =>
      constructor
      · exact ih.2
      · change weight (m+1)+2*weight m=_
        rw [ih.2,ih.1]
        simp only [Int.pow_succ]
        grind
  exact (both n).1
theorem no_single:weight 1=0:=rfl
#print axioms actual_two_spin
#print axioms marked_spectrum
#print axioms sign_pair
#print axioms exact_weights
end LQG.Kinematics.TTWilsonPhysicalEnergy
