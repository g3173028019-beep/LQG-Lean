import LQG.SpinFoam.MelonRelativeTraceGram

/-! Local algebraic inverse of the six relative trace coordinates of
three determinant-one node matrices. Over a field with i²=-1 and
square roots, a nondegenerate first two Gram pivots allow every
prescribed six-trace tuple to be realized. This is a genuine
2×2 SL₂ matrix construction, not an assumption that arbitrary
six edge matrices are independent. Branch smoothness and physical
measure disintegration remain separate. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

structure TraceVec (K : Type) where
  x : K
  y : K
  z : K

def traceDot (v w : TraceVec K) : K := v.x*w.x+v.y*w.y+v.z*w.z

def traceNode (ι a : K) (v : TraceVec K) : Mat K :=
  ⟨a/2+v.x,v.y+ι*v.z,v.y-ι*v.z,a/2-v.x⟩

theorem trace_node_trace (ι a : K) (v : TraceVec K) (h2 : (2:K)≠0) :
    tr (traceNode ι a v)=a := by
  simp only [traceNode,tr];grind

theorem trace_node_det (ι a : K) (v : TraceVec K)
    (hi : ι^2= -1) (h2 : (2:K)≠0) :
    det (traceNode ι a v)=a^2/4-traceDot v v := by
  simp only [traceNode,traceDot,det];grind

theorem trace_node_pair (ι a b : K) (v w : TraceVec K)
    (hi : ι^2= -1) (h2 : (2:K)≠0) :
    tr (matMul (traceNode ι a v) (adjugate (traceNode ι b w)))=
      a*b/2-2*traceDot v w := by
  simp only [traceNode,traceDot,adjugate,matMul,tr];grind

def halfGramDiagonal (a : K) : K := a^2/4-1
def halfGramOffdiag (a b r : K) : K := (a*b/2-r)/2

theorem determinant_one_from_pivot (ι a : K) (v : TraceVec K)
    (hi : ι^2= -1) (h2 : (2:K)≠0)
    (h : traceDot v v=halfGramDiagonal a) :
    det (traceNode ι a v)=1 := by
  rw [trace_node_det ι a v hi h2,h]
  unfold halfGramDiagonal;grind

theorem pair_trace_from_pivot (ι a b r : K) (v w : TraceVec K)
    (hi : ι^2= -1) (h2 : (2:K)≠0)
    (h : traceDot v w=halfGramOffdiag a b r) :
    tr (matMul (traceNode ι a v) (adjugate (traceNode ι b w)))=r := by
  rw [trace_node_pair ι a b v w hi h2,h]
  unfold halfGramOffdiag;grind

def firstPivot (a : K) : K := halfGramDiagonal a

def secondX (a b p s : K) : K := halfGramOffdiag a b p/s

def secondPivot (a b p s : K) : K := halfGramDiagonal b-(secondX a b p s)^2

def thirdX (a c q s : K) : K := halfGramOffdiag c a q/s

def thirdY (a b c p q r s t : K) : K :=
  (halfGramOffdiag b c r-secondX a b p s*thirdX a c q s)/t

def thirdPivot (a b c p q r s t : K) : K :=
  halfGramDiagonal c-(thirdX a c q s)^2-(thirdY a b c p q r s t)^2

def traceVecA (s : K) : TraceVec K := ⟨s,0,0⟩
def traceVecB (a b p s t : K) : TraceVec K := ⟨secondX a b p s,t,0⟩
def traceVecC (a b c p q r s t u : K) : TraceVec K :=
  ⟨thirdX a c q s,thirdY a b c p q r s t,u⟩

theorem pivot_A_diag (a s : K) (hs : s^2=firstPivot a) :
    traceDot (traceVecA s) (traceVecA s)=halfGramDiagonal a := by
  simp only [traceDot,traceVecA];unfold firstPivot at hs;grind

theorem pivot_B_diag (a b p s t : K) (ht : t^2=secondPivot a b p s) :
    traceDot (traceVecB a b p s t) (traceVecB a b p s t)=halfGramDiagonal b := by
  simp only [traceDot,traceVecB];unfold secondPivot at ht;grind

theorem pivot_C_diag (a b c p q r s t u : K) (hu : u^2=thirdPivot a b c p q r s t) :
    traceDot (traceVecC a b c p q r s t u) (traceVecC a b c p q r s t u)=halfGramDiagonal c := by
  simp only [traceDot,traceVecC];unfold thirdPivot at hu;grind

theorem pivot_AB (a b p s t : K) (hs : s≠0) :
    traceDot (traceVecA s) (traceVecB a b p s t)=halfGramOffdiag a b p := by
  simp only [traceDot,traceVecA,traceVecB,secondX];grind

theorem pivot_CA (a b c p q r s t u : K) (hs : s≠0) :
    traceDot (traceVecC a b c p q r s t u) (traceVecA s)=halfGramOffdiag c a q := by
  simp only [traceDot,traceVecA,traceVecC,thirdX];grind

theorem pivot_BC (a b c p q r s t u : K) (ht : t≠0) :
    traceDot (traceVecB a b p s t) (traceVecC a b c p q r s t u)=halfGramOffdiag b c r := by
  simp only [traceDot,traceVecB,traceVecC,thirdY];grind

/-- Exact constructor from the six physical trace coordinates and
three square-root choices for the two diagonal Gram pivots and final
oriented volume. A zero final root is allowed. -/
theorem six_trace_matrix_realization (ι a b c p q r s t u : K)
    (hi : ι^2= -1) (h2 : (2:K)≠0) (hs0 : s≠0) (ht0 : t≠0)
    (hs : s^2=firstPivot a) (ht : t^2=secondPivot a b p s)
    (hu : u^2=thirdPivot a b c p q r s t) :
    ∃A B C:Mat K,det A=1 ∧ det B=1 ∧ det C=1 ∧
      tr A=a ∧ tr B=b ∧ tr C=c ∧
      tr (matMul A (adjugate B))=p ∧
      tr (matMul C (adjugate A))=q ∧ tr (matMul B (adjugate C))=r := by
  let x:=traceVecA s
  let y:=traceVecB a b p s t
  let z:=traceVecC a b c p q r s t u
  exact ⟨traceNode ι a x,traceNode ι b y,traceNode ι c z,
    determinant_one_from_pivot ι a x hi h2 (pivot_A_diag a s hs),
    determinant_one_from_pivot ι b y hi h2 (pivot_B_diag a b p s t ht),
    determinant_one_from_pivot ι c z hi h2 (pivot_C_diag a b c p q r s t u hu),
    trace_node_trace ι a x h2,trace_node_trace ι b y h2,trace_node_trace ι c z h2,
    pair_trace_from_pivot ι a b p x y hi h2 (pivot_AB a b p s t hs0),
    pair_trace_from_pivot ι c a q z x hi h2 (pivot_CA a b c p q r s t u hs0),
    pair_trace_from_pivot ι b c r y z hi h2 (pivot_BC a b c p q r s t u ht0)⟩

/-- If complex square roots are available, the nonzero leading
principal Gram minors are sufficient for six-trace realization. -/
theorem six_trace_generic_surjectivity (ι a b c p q r : K)
    (hi : ι^2= -1) (h2 : (2:K)≠0) (roots : ∀v:K,∃s:K,s^2=v)
    (hA : firstPivot a≠0)
    (hAB : firstPivot a*halfGramDiagonal b-(halfGramOffdiag a b p)^2≠0) :
    ∃A B C:Mat K,det A=1 ∧ det B=1 ∧ det C=1 ∧
      tr A=a ∧ tr B=b ∧ tr C=c ∧
      tr (matMul A (adjugate B))=p ∧
      tr (matMul C (adjugate A))=q ∧ tr (matMul B (adjugate C))=r := by
  obtain ⟨s,hs⟩:=roots (firstPivot a)
  have hs0 : s≠0 := by grind
  have E : firstPivot a*secondPivot a b p s=
      firstPivot a*halfGramDiagonal b-(halfGramOffdiag a b p)^2 := by
    unfold secondPivot secondX
    grind
  have ht0 : secondPivot a b p s≠0 := by
    intro H
    rw [H] at E
    apply hAB
    symm;grind
  obtain ⟨t,ht⟩:=roots (secondPivot a b p s)
  have T:t≠0 := by grind
  obtain ⟨u,hu⟩:=roots (thirdPivot a b c p q r s t)
  exact six_trace_matrix_realization ι a b c p q r s t u hi h2 hs0 T hs ht hu

#print axioms trace_node_pair
#print axioms six_trace_matrix_realization
#print axioms six_trace_generic_surjectivity
end LQG.SpinFoam.ClosedTransport
