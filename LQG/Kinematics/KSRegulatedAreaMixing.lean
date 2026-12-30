import LQG.Kinematics.KSAreaCrossingWilson
/-! Live 2×2 mixed channel of the regulated area-square, not a pair
of independent scalar radicands. In the basis s and −i times the true
z insertion, Jz interchanges the two. κ includes physical endpoint
normalisation or the size of the positive regulator kernel. -/
namespace LQG.Kinematics.KS.AreaCross.Mixing
open Lean.Grind
variable {R:Type}[CommRing R]
def block (k r:R)(v:R×R):R×R:=
 ((3*k*k+r*r)*v.1+(2*k*r)*v.2,(2*k*r)*v.1+(k*k+r*r)*v.2)
def tr (k r:R):R:=4*k*k+2*r*r
def det (k r:R):R:=3*k^4+r^4
def disc (k r:R):R:=k^4+4*k*k*r*r
theorem char_eq (k r l:R):
 (3*k*k+r*r-l)*(k*k+r*r-l)-(2*k*r)^2=(l-(2*k*k+r*r))^2-disc k r:=by
 dsimp [disc];grind
theorem determinant (k r:R):(3*k*k+r*r)*(k*k+r*r)-(2*k*r)^2=det k r:=by
 dsimp [det];grind
theorem CH (k r:R)(x:R×R):
 (block k r (block k r x)).1=tr k r*(block k r x).1-det k r*x.1 ∧
 (block k r (block k r x)).2=tr k r*(block k r x).2-det k r*x.2:=by
 dsimp [block,tr,det];constructor <;> grind
/-- Candidate numerator for the positive matrix square root, with
z=√det and denominator √(tr+2z); this verifies its true square. -/
def numer (k r z:R)(x:R×R):R×R:=((block k r x).1+z*x.1,(block k r x).2+z*x.2)
theorem square (k r z:R)(root:z*z=det k r)(x:R×R):
 (numer k r z (numer k r z x)).1=(tr k r+2*z)*(block k r x).1 ∧
 (numer k r z (numer k r z x)).2=(tr k r+2*z)*(block k r x).2:=by
 have a:=congrArg (fun v:R=>v*x.1) root;have b:=congrArg (fun v:R=>v*x.2) root
 dsimp [numer,tr,block,det] at *;constructor <;> grind
/-- In the positively rephased basis, Casimir acts by 3 vs 1,
Jz exchanges s and t; linear coupling 2κr is genuine. -/
theorem true_sources (k r:R):
 block k r (1,0)=(3*k*k+r*r,2*k*r) ∧ block k r (0,1)=(2*k*r,k*k+r*r):=by
 constructor <;> apply Prod.ext <;> dsimp [block] <;> grind
#print axioms square
end LQG.Kinematics.KS.AreaCross.Mixing
