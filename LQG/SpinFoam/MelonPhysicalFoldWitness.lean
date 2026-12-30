import LQG.SpinFoam.MelonFoldRealPhaseRank

/-! Explicit three normalized SL₂(ℝ) node matrices of the actual K4
two-vertex melon, rooted at identity. The Pauli triple is coplanar but
not collinear. All six edges have distinct eigenvalues. The covectors of
edges 31 and 23 are respectively purely imaginary and real nonzero:
the six real boost/twist return-phase directions DO survive this fold.
Rational matrix and trace identities are kernel-evaluated exactly. -/
namespace LQG.SpinFoam.ClosedTransport.FoldWitness
open Lean.Grind Std

def A : Mat Rat := ⟨2,0,0,1/2⟩
def B : Mat Rat := ⟨3/5,4/5,-4/5,3/5⟩
def C : Mat Rat := ⟨35/16,9/16,-9/16,5/16⟩

def a:=tr A
def b:=tr B
def c:=tr C
def p:=tr (matMul A (adjugate B))
def q:=tr (matMul C (adjugate A))
def r:=tr (matMul B (adjugate C))

theorem real_nodes_det_one : det A=1 ∧ det B=1 ∧ det C=1 := by decide +kernel
theorem six_actual_edge_traces :
    a=5/2 ∧ b=6/5 ∧ c=5/2 ∧ p=3/2 ∧ q=55/32 ∧ r=12/5 := by decide +kernel
theorem actual_roots_all_regular : (a^2-4)≠0 ∧ (b^2-4)≠0 ∧ (c^2-4)≠0 ∧
    (p^2-4)≠0 ∧ (q^2-4)≠0 ∧ (r^2-4)≠0 := by decide +kernel

def α:Rat:=5/4
def β:Rat:=45/64
def h:Rat:= -47/64

def mscale (k:Rat) (X:Mat Rat):Mat Rat:=⟨k*X.a,k*X.b,k*X.c,k*X.d⟩
theorem original_node_linear_relation :
    C=matAdd (scalarMat h) (matAdd (mscale α A) (mscale β B)) := by
  apply mat_ext <;> decide +kernel

theorem actual_gram_plane :
    sixGramMatrix a b c p q r=planeGramModel (9/16) 0 (-16/25) α β := by
  apply mat3_ext <;> decide +kernel

theorem first_two_pivots_and_fold :
    let G:=sixGramMatrix a b c p q r
    G.a=9/16 ∧ G.a*G.e-G.b^2= -(9/25) ∧ mat3Det G=0 ∧ h=(c-α*a-β*b)/2 := by decide +kernel

theorem actual_normal_discriminants :
    α^2*(q^2-4)= -(26775/16384) ∧ β^2*(r^2-4)=891/1024 := by decide +kernel

/- The sign test needed by the real rank theorem does not choose a
branch: opposite square roots give the same positive or negative
real square. -/
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem roots_opposite_discriminants (x y u v:R)
    (first:x*y=0) (second:u*v=0) (elliptic:x^2-y^2<0) (hyperbolic:0<u^2-v^2) :
    FoldReal.signedArea (x,y) (u,v)≠0 := by
  have X:=OrderedRing.sq_nonneg (a:=x)
  have V:=OrderedRing.sq_nonneg (a:=v)
  have yn:y≠0 := by intro Y;rw [Y] at elliptic;grind
  have un:u≠0 := by intro U;rw [U] at hyperbolic;grind
  obtain x0|y0:=Field.of_mul_eq_zero first
  · obtain u0|v0:=Field.of_mul_eq_zero second
    · contradiction
    · unfold FoldReal.signedArea
      dsimp only
      rw [x0,v0]
      grind
  · contradiction

theorem fold_two_phases_regardless_of_gamma (γ μ ν x y u v:R) (rest:R×R)
    (first:x*y=0) (second:u*v=0) (elliptic:x^2-y^2<0) (hyperbolic:0<u^2-v^2) :
    ∃w z:R×R,FoldReal.phase γ w=μ ∧ FoldReal.phase γ z=ν ∧
      FoldReal.addC rest (FoldReal.addC (FoldReal.timesC (x,y) w) (FoldReal.timesC (u,v) z))=(0,0) := by
  apply FoldReal.lift_last_two_phases
  · exact roots_opposite_discriminants x y u v first second elliptic hyperbolic
  · have S:=OrderedRing.sq_nonneg (a:=γ)
    have O:=OrderedRing.zero_lt_one (R:=R)
    grind

#print axioms original_node_linear_relation
#print axioms first_two_pivots_and_fold
#print axioms actual_normal_discriminants
#print axioms fold_two_phases_regardless_of_gamma
end LQG.SpinFoam.ClosedTransport.FoldWitness
