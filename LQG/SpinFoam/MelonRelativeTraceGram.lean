import LQG.SpinFoam.MelonMixedParabolicStrata

/-! Exact character-coordinate relation for three non-root node
matrices of the physical K4 relative-frame graph. Removing the half
trace of each matrix leaves a vector in the three-dimensional
traceless algebra. Its trace Gram matrix is completely determined
by the six relative edge traces. The oriented triple product is
fixed up to one square-root choice, with square = -det(Gram)/2.
This is useful both near mixed exceptional strata and regular
resonance; it is not a measure-submersion claim. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

def tracelessPart (M : Mat K) : Mat K := shifted M (tr M/2)

def tracePair (A B : Mat K) : K := tr (matMul A B)
def traceTriple (A B C : Mat K) : K := tr (matMul (matMul A B) C)

def traceGramDet (A B C : Mat K) : K :=
  tracePair A A*tracePair B B*tracePair C C+
    2*tracePair A B*tracePair B C*tracePair C A-
    tracePair A A*(tracePair B C)^2-
    tracePair B B*(tracePair C A)^2-
    tracePair C C*(tracePair A B)^2

theorem trace_zero_part (M : Mat K) (h2:(2:K)≠0) :
    tr (tracelessPart M)=0 := by
  simp only [tracelessPart,shifted,tr]
  grind

theorem trace_pair_symm (A B : Mat K) : tracePair A B=tracePair B A :=
  trace_product_swap A B

theorem trace_relative_product (A B : Mat K) :
    tracePair A B+tr (matMul A (adjugate B))=tr A*tr B := by
  simp only [tracePair,matMul,adjugate,tr]
  grind

theorem traceless_pair_diagonal (M : Mat K) (hd : det M=1) (h2:(2:K)≠0) :
    tracePair (tracelessPart M) (tracelessPart M)=(tr M)^2/2-2 := by
  simp only [tracePair,tracelessPart,shifted,matMul,tr,det] at *
  grind

theorem traceless_pair_relative (A B : Mat K) (h2:(2:K)≠0) :
    tracePair (tracelessPart A) (tracelessPart B)=
      tr A*tr B/2-tr (matMul A (adjugate B)) := by
  simp only [tracePair,tracelessPart,shifted,matMul,adjugate,tr]
  grind

def slVec (a b c : K) : Mat K := ⟨a,b,c,-a⟩

theorem trace_zero_components (A : Mat K) (h : tr A=0) :
    A=slVec A.a A.b A.c := by
  apply mat_ext
  · rfl
  · rfl
  · rfl
  · simp only [slVec,tr] at h ⊢
    grind

theorem trace_triple_components (a b c d e f g h i : K) :
    traceTriple (slVec a b c) (slVec d e f) (slVec g h i)=
      a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g) := by
  simp only [traceTriple,matMul,tr,slVec]
  grind

theorem trace_pair_components (a b c d e f : K) :
    tracePair (slVec a b c) (slVec d e f)=2*a*d+b*f+c*e := by
  simp only [tracePair,matMul,tr,slVec]
  grind

theorem traceless_triple_alternating (A B C : Mat K)
    (hA : tr A=0) (hB : tr B=0) (hC : tr C=0) :
    traceTriple A B C= -(traceTriple B A C) ∧
      traceTriple A B C= -(traceTriple A C B) := by
  rw [trace_zero_components A hA,trace_zero_components B hB,trace_zero_components C hC]
  simp only [trace_triple_components]
  constructor <;> grind

theorem traceless_gram_square (A B C : Mat K)
    (hA : tr A=0) (hB : tr B=0) (hC : tr C=0) :
    2*(traceTriple A B C)^2+traceGramDet A B C=0 := by
  rw [trace_zero_components A hA,trace_zero_components B hB,trace_zero_components C hC]
  simp only [traceGramDet,trace_pair_components,trace_triple_components]
  grind

def relativeGramDiagonal (a : K) : K := a^2/2-2

def relativeGramOffdiag (a b r : K) : K := a*b/2-r

def gramFromSix (a b c p q r : K) : K :=
  let x:=relativeGramDiagonal a
  let y:=relativeGramDiagonal b
  let z:=relativeGramDiagonal c
  let l:=relativeGramOffdiag a b p
  let m:=relativeGramOffdiag b c r
  let n:=relativeGramOffdiag c a q
  x*y*z+2*l*m*n-x*m^2-y*n^2-z*l^2

def sixTraceGram (A B C : Mat K) : K :=
  gramFromSix (tr A) (tr B) (tr C)
    (tr (matMul A (adjugate B))) (tr (matMul C (adjugate A))) (tr (matMul B (adjugate C)))

theorem trace_gram_from_six_edges (A B C : Mat K)
    (hA:det A=1) (hB:det B=1) (hC:det C=1) (h2:(2:K)≠0) :
    traceGramDet (tracelessPart A) (tracelessPart B) (tracelessPart C)=sixTraceGram A B C := by
  simp only [traceGramDet,sixTraceGram,gramFromSix,relativeGramDiagonal,relativeGramOffdiag]
  rw [traceless_pair_diagonal A hA h2,traceless_pair_diagonal B hB h2,
    traceless_pair_diagonal C hC h2,traceless_pair_relative A B h2,
    traceless_pair_relative B C h2,traceless_pair_relative C A h2]

theorem relative_character_square (A B C : Mat K)
    (hA:det A=1) (hB:det B=1) (hC:det C=1) (h2:(2:K)≠0) :
    2*(traceTriple (tracelessPart A) (tracelessPart B) (tracelessPart C))^2+
      sixTraceGram A B C=0 := by
  rw [←trace_gram_from_six_edges A B C hA hB hC h2]
  exact traceless_gram_square _ _ _ (trace_zero_part A h2) (trace_zero_part B h2) (trace_zero_part C h2)

theorem mixed_stratum_gram_det (K : Type) [Field K] (h2:(2:K)≠0) :
    gramFromSix (2:K) 2 2 (-2) (-2) (-2)=128 := by
  simp only [gramFromSix,relativeGramDiagonal,relativeGramOffdiag]
  grind

theorem positive_stratum_gram_det (K : Type) [Field K] (h2:(2:K)≠0) :
    gramFromSix (2:K) 2 2 2 2 2=0 := by
  simp only [gramFromSix,relativeGramDiagonal,relativeGramOffdiag]
  grind

#print axioms trace_zero_part
#print axioms traceless_pair_relative
#print axioms traceless_triple_alternating
#print axioms traceless_gram_square
#print axioms relative_character_square
#print axioms mixed_stratum_gram_det
end LQG.SpinFoam.ClosedTransport
