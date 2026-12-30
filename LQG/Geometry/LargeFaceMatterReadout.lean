import LQG.Kinematics.WilsonPetalOrientation
namespace LQG.Geometry.LargeFaceMatterReadout
open Lean.Grind LQG.Kinematics.PetalOrientation
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]

/-- Twice the projection onto the one-excitation relative mode e_i-e_j in an
arbitrary number of equally coloured positive faces. It annihilates the
center, so agrees on the true highest-weight relative subspace. -/
def gap (i j:ι) (v:ι→R) (x:ι):R :=
 if x=i then v i-v j else if x=j then v j-v i else 0

theorem gap_square (i j:ι) (h:i≠j) (v:ι→R) (x:ι):
 gap i j (gap i j v) x=2*gap i j v x := by
 by_cases hi:x=i <;> by_cases hj:x=j <;> simp [gap,h,Ne.symm h,hi,hj] <;> grind

theorem shared_face (i j k:ι) (h:i≠j) (g:j≠k) (f:i≠k) (v:ι→R) (x:ι):
 gap i j (gap j k (gap i j v)) x = gap i j v x := by
 by_cases hi:x=i <;> by_cases hj:x=j <;>
  simp [gap,h,Ne.symm h,g,Ne.symm g,f,Ne.symm f,hi,hj] <;> grind

def d12 (a:V R):V R:=⟨a.x-a.y,a.y-a.x,0⟩
def d23 (a:V R):V R:=⟨0,a.y-a.z,a.z-a.y⟩
def skew (a:V R):V R:=(d12 (d23 a)).plus (d23 (d12 a)).neg
/-- Signed triple from the commutator; on the SU(2) highest subspace the
square of this explicit skew map is minus three times identity. -/
theorem skew_square (a:V R) (h:a.x+a.y+a.z=0):
 (skew (skew a)).x=(-3)*a.x ∧ (skew (skew a)).y=(-3)*a.y ∧
    (skew (skew a)).z=(-3)*a.z := by
 dsimp [skew,d12,d23,V.plus,V.neg]; constructor <;> first | grind | (constructor <;> grind)

def wedge (j g:R):R:=(j*(j+1))^2-g^2-g
/-- Bianchi's actual squared wedge, retaining the quantum linear term. -/
theorem wedge_channels (j:R):
 wedge j (j^2)=2*j^3 ∧ wedge j (j^2-2*j)=6*j^3-4*j^2+2*j := by
 dsimp [wedge]; constructor <;> grind

/-- Exact two-color recoupling polynomial, including its large-spin leading
coefficient (2m+1), in uniform area units h=1/J. -/
def scaledPair (a b m h:R):R:=2*a*b-2*m*(a+b)*h+m*(m-1)*h^2
theorem pair_wedge_expansion (a b m h:R):
  4*a*(a+h)*b*(b+h) -(scaledPair a b m h)^2-2*h^2*(scaledPair a b m h)
  =4*(2*m+1)*a*b*(a+b)*h
    -4*(m^2*(a+b)^2+a*b*m*(m-1))*h^2
    +4*m*(a+b)*(m*(m-1)+1)*h^3
    -m*(m-1)*(m*(m-1)+2)*h^4 := by
 dsimp [scaledPair]; grind

#print axioms pair_wedge_expansion
#print axioms shared_face
#print axioms skew_square
#print axioms wedge_channels
end LQG.Geometry.LargeFaceMatterReadout
