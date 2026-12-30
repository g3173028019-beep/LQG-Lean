import LQG.SpinFoam.PrincipalGramComplex
import LQG.SpinFoam.DoubleExtremeStarCoherence

/-! Exact finite paired coherent shape sewing and an explicit
regular closed four-area-vector geometry. The noncompact Q and its
uniform floor, dual slot transport, and LS identification are the
analytical physical inputs documented alongside this module. -/
namespace LQG.SpinFoam.PrincipalGramAlgebra
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

theorem cNormSq_linear_combination {n : Nat} (x y : CVector K n) (a b : K) :
    cNormSq ( (fun i=>a*x.1 i+b*y.1 i),
              (fun i=>a*x.2 i+b*y.2 i)) =
      a^2*cNormSq x+2*a*b*cInnerRe x y+b^2*cNormSq y := by
  simp only [cNormSq,cInnerRe,normSq_linear_combination]
  grind only

/-- Matched conjugate rays retain a square of the positive
one-cell transition, not merely some arbitrary off-diagonal ray. -/
theorem unit_complex_cauchy {n : Nat} (x y : CVector K n)
    (hx:cNormSq x=1) : (cInnerRe x y)^2≤cNormSq y := by
  have h:=cNormSq_nonneg
    ((fun i=> (-(cInnerRe x y))*x.1 i+1*y.1 i),
     (fun i=> (-(cInnerRe x y))*x.2 i+1*y.2 i))
  rw [cNormSq_linear_combination,hx] at h
  grind only

theorem matched_conjugate_theta_floor {m n : Nat}
    (A : CMatrix K m n) (x : CVector K n) (c : K)
    (hA:c^2≤cNormSq (cAnalysis A x)) :
    c^2≤cInnerRe x (cGram A x) := by
  rw [complex_gram_energy]
  exact hA

/-- When the physically identified local Q maps carry a uniform
positive Rayleigh floor, the complete common-side Gram is bounded
on every matched coherent shape, not just in Hilbert-Schmidt norm. -/
theorem matched_self_theta_rayleigh_floor {n : Nat}
    (Q : CMatrix K n n) (x : CVector K n) (c : K)
    (hc:0≤c) (hx:cNormSq x=1)
    (hQ:c≤cInnerRe x (cAnalysis Q x)) :
    c^2≤cInnerRe x (cGram Q x) := by
  have h1:0≤cInnerRe x (cAnalysis Q x) := by grind
  have h2:=OrderedRing.mul_le_mul_of_nonneg_right hQ hc
  have h3:=OrderedRing.mul_le_mul_of_nonneg_left hQ h1
  have h4:=unit_complex_cauchy x (cAnalysis Q x) hx
  rw [complex_gram_energy]
  grind

end LQG.SpinFoam.PrincipalGramAlgebra

namespace LQG.SpinFoam.MatchedThetaLocalMetric
open Lean.Grind Std
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

structure V3 (K : Type) where
  x : K
  y : K
  z : K
  deriving DecidableEq

def add (u v : V3 K) : V3 K := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def neg (u : V3 K) : V3 K := ⟨-u.x,-u.y,-u.z⟩
def zero : V3 K := ⟨0,0,0⟩
def sq (u : V3 K) : K := u.x^2+u.y^2+u.z^2
def cross (u v : V3 K) : V3 K :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def triple (u v w : V3 K) : K := u.x*(cross v w).x+u.y*(cross v w).y+u.z*(cross v w).z

def area1 (x c : K) : V3 K := ⟨x,0,c/2⟩
def area2 (x c : K) : V3 K := ⟨-x,0,c/2⟩
def area3 (y z : K) : V3 K := ⟨0,y,z⟩
def area4 (y z c : K) : V3 K := ⟨0,-y,-c-z⟩

/-- Exact closed oriented area-vector data for the actual
paired tetrahedral caps at (a,a,B,C). -/
theorem area_closure (x y z c : K) :
    add (add (area1 x c) (area2 x c))
        (add (area3 y z) (area4 y z c))=zero := by
  unfold add area1 area2 area3 area4 zero
  congr <;> grind

theorem first_two_area_norm (x c a : K) (h:x^2+(c/2)^2=a^2) :
    sq (area1 x c)=a^2 ∧ sq (area2 x c)=a^2 := by
  unfold sq area1 area2
  constructor <;> grind only

theorem last_two_area_norm (y z b c : K)
    (h:y^2+z^2=b^2) (hz:2*c*z=-(b^2)) :
    sq (area3 y z)=b^2 ∧ sq (area4 y z c)=c^2 := by
  unfold sq area3 area4
  constructor <;> grind only

theorem determinant_exact (x y z c : K) :
    triple (area1 x c) (area2 x c) (area3 y z)=-(x*y*c) := by
  unfold triple cross area1 area2 area3
  grind

theorem determinant_strict (x y z c : K)
    (hx:0<x) (hy:0<y) (hc:0<c) :
    triple (area1 x c) (area2 x c) (area3 y z) < 0 := by
  rw [determinant_exact]
  have p:=OrderedRing.mul_pos (OrderedRing.mul_pos hx hy) hc
  grind

theorem cross_dual (u v : V3 K) : cross (neg u) (neg v)=cross u v := by
  cases u
  cases v
  unfold cross neg
  congr 1 <;> grind only

theorem determinant_dual (u v w : V3 K) :
    triple (neg u) (neg v) (neg w)=-(triple u v w) := by
  rw [triple,cross_dual]
  unfold neg triple
  grind only

/-- Squared triangle length formula from two adjacent oriented
face area vectors and the nonzero tetrahedral determinant. It is
invariant under the simultaneous reversal of all four normals
(the dual coherent intertwiner has identical intrinsic lengths). -/
def edgeLengthSq (u v : V3 K) (detAbs : K) : K :=
  2*sq (cross u v)/detAbs

theorem dual_intrinsic_edge (u v : V3 K) (d : K) :
    edgeLengthSq (neg u) (neg v) d=edgeLengthSq u v d := by
  rw [edgeLengthSq,cross_dual,edgeLengthSq]

/-- Quantitative explicit determinant lower at the genuine scale J.
The positive geometric factors are certified by the macro boxes. -/
theorem determinant_margin (x y z c J alpha beta chi : K)
    (hJ:0≤J) (ha:0≤alpha) (hb:0≤beta) (hc:0≤chi)
    (hx:alpha*J≤x) (hy:beta*J≤y) (hz:chi*J≤c) :
    alpha*beta*chi*J^3≤ -(triple (area1 x c) (area2 x c) (area3 y z)) := by
  rw [determinant_exact]
  have ax:=OrderedRing.mul_nonneg ha hJ
  have byy:=OrderedRing.mul_nonneg hb hJ
  have cx:=OrderedRing.mul_nonneg hc hJ
  have xp:0≤x := by grind
  have yp:0≤y := by grind
  have zp:0≤c := by grind
  have h1:=OrderedRing.mul_le_mul_of_nonneg_right hx byy
  have h2:=OrderedRing.mul_le_mul_of_nonneg_left hy xp
  have h3:alpha*J*(beta*J)≤x*y:=IsPreorder.le_trans _ _ _ h1 h2
  have h4:=OrderedRing.mul_le_mul_of_nonneg_right h3 cx
  have h5:=OrderedRing.mul_le_mul_of_nonneg_left hz (OrderedRing.mul_nonneg xp yp)
  have h6:=IsPreorder.le_trans _ _ _ h4 h5
  grind only

#print axioms LQG.SpinFoam.PrincipalGramAlgebra.matched_self_theta_rayleigh_floor
#print axioms area_closure
#print axioms determinant_margin
#print axioms last_two_area_norm
#print axioms dual_intrinsic_edge
end LQG.SpinFoam.MatchedThetaLocalMetric
