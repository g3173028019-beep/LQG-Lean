import LQG.SpinFoam.MelonTraceCayleyCoordinates

/-! Full algebraic relative-character chart of the actual three
normalized non-root SL₂ matrices. The six relative traces determine
the Gram of their traceless Pauli components. With three nonzero
Gram pivots, the triangular pivot frame T is invertible; the actual
frame is O*T. Near a selected base orthogonal frame O0, O=O0*Cayley(A)
with A skew, adding exactly three complex spectator coordinates.
Both extraction from arbitrary physical nodes and reconstruction from
these nine local coordinates are checked. Smooth branch and measure
attachments remain separate. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

def pauliCoordinates (ι : K) (A : Mat K) : TraceVec K :=
  ⟨(A.a-A.d)/2,(A.b+A.c)/2,(A.b-A.c)/(2*ι)⟩

theorem pauli_recovery (ι : K) (A : Mat K) (hi:ι^2= -1) (h2:(2:K)≠0) :
    traceNode ι (tr A) (pauliCoordinates ι A)=A := by
  have in0:ι≠0 := by
    intro H
    rw [H] at hi
    exact Field.zero_ne_one (α:=K) (by grind)
  apply mat_ext <;> simp only [pauliCoordinates,traceNode,tr] <;> grind

theorem pauli_diag (ι : K) (A : Mat K) (hi:ι^2= -1) (h2:(2:K)≠0)
    (hd:det A=1) :
    traceDot (pauliCoordinates ι A) (pauliCoordinates ι A)=halfGramDiagonal (tr A) := by
  have H:=trace_node_det ι (tr A) (pauliCoordinates ι A) hi h2
  rw [pauli_recovery ι A hi h2,hd] at H
  unfold halfGramDiagonal
  grind

theorem pauli_pair (ι : K) (A B : Mat K) (hi:ι^2= -1) (h2:(2:K)≠0) :
    traceDot (pauliCoordinates ι A) (pauliCoordinates ι B)=
      halfGramOffdiag (tr A) (tr B) (tr (matMul A (adjugate B))) := by
  have H:=trace_node_pair ι (tr A) (tr B) (pauliCoordinates ι A) (pauliCoordinates ι B) hi h2
  rw [pauli_recovery ι A hi h2,pauli_recovery ι B hi h2] at H
  unfold halfGramOffdiag
  grind

def traceColumns (x y z : TraceVec K) : TraceMat3 K :=
  ⟨x.x,y.x,z.x,x.y,y.y,z.y,x.z,y.z,z.z⟩

def columnFirst (A:TraceMat3 K) : TraceVec K := ⟨A.a,A.d,A.g⟩
def columnSecond (A:TraceMat3 K) : TraceVec K := ⟨A.b,A.e,A.h⟩
def columnThird (A:TraceMat3 K) : TraceVec K := ⟨A.c,A.f,A.i⟩

theorem columns_recover (A:TraceMat3 K) :
    traceColumns (columnFirst A) (columnSecond A) (columnThird A)=A := by cases A;rfl

theorem trace_column_gram (x y z : TraceVec K) :
    mat3Gram (traceColumns x y z)=
      ⟨traceDot x x,traceDot x y,traceDot x z,
        traceDot y x,traceDot y y,traceDot y z,
        traceDot z x,traceDot z y,traceDot z z⟩ := rfl

theorem trace_dot_symmetric (x y : TraceVec K) : traceDot x y=traceDot y x := by
  unfold traceDot;grind

def actualPauliFrame (ι : K) (A B C : Mat K) : TraceMat3 K :=
  traceColumns (pauliCoordinates ι A) (pauliCoordinates ι B) (pauliCoordinates ι C)

def sixPivotFrame (a b c p q r s t u : K) : TraceMat3 K :=
  traceColumns (traceVecA s) (traceVecB a b p s t) (traceVecC a b c p q r s t u)

theorem six_pivot_frame_upper (a b c p q r s t u : K) :
    sixPivotFrame a b c p q r s t u =
      upperFrame s (secondX a b p s) t (thirdX a c q s) (thirdY a b c p q r s t) u := rfl

theorem six_pivot_frame_det (a b c p q r s t u : K) :
    mat3Det (sixPivotFrame a b c p q r s t u)=s*t*u := by
  rw [six_pivot_frame_upper,upper_frame_det]

theorem six_pivot_gram (a b c p q r s t u : K)
    (hs0:s≠0) (ht0:t≠0)
    (hs:s^2=firstPivot a) (ht:t^2=secondPivot a b p s)
    (hu:u^2=thirdPivot a b c p q r s t) :
    mat3Gram (sixPivotFrame a b c p q r s t u)=
      ⟨halfGramDiagonal a,halfGramOffdiag a b p,halfGramOffdiag c a q,
        halfGramOffdiag a b p,halfGramDiagonal b,halfGramOffdiag b c r,
        halfGramOffdiag c a q,halfGramOffdiag b c r,halfGramDiagonal c⟩ := by
  unfold sixPivotFrame
  rw [trace_column_gram]
  apply mat3_ext <;> dsimp only
  · exact pivot_A_diag _ _ hs
  · exact pivot_AB _ _ _ _ _ hs0
  · rw [trace_dot_symmetric]
    exact pivot_CA _ _ _ _ _ _ _ _ _ hs0
  · rw [trace_dot_symmetric]
    exact pivot_AB _ _ _ _ _ hs0
  · exact pivot_B_diag _ _ _ _ _ ht
  · exact pivot_BC _ _ _ _ _ _ _ _ _ ht0
  · exact pivot_CA _ _ _ _ _ _ _ _ _ hs0
  · rw [trace_dot_symmetric]
    exact pivot_BC _ _ _ _ _ _ _ _ _ ht0
  · exact pivot_C_diag _ _ _ _ _ _ _ _ _ hu

def sixGramMatrix (a b c p q r:K) : TraceMat3 K :=
  ⟨halfGramDiagonal a,halfGramOffdiag a b p,halfGramOffdiag c a q,
    halfGramOffdiag a b p,halfGramDiagonal b,halfGramOffdiag b c r,
    halfGramOffdiag c a q,halfGramOffdiag b c r,halfGramDiagonal c⟩

theorem actual_six_gram (ι:K) (A B C:Mat K) (hi:ι^2= -1) (h2:(2:K)≠0)
    (dA:det A=1) (dB:det B=1) (dC:det C=1) :
    mat3Gram (actualPauliFrame ι A B C)=sixGramMatrix (tr A) (tr B) (tr C)
      (tr (matMul A (adjugate B))) (tr (matMul C (adjugate A))) (tr (matMul B (adjugate C))) := by
  unfold actualPauliFrame sixGramMatrix
  rw [trace_column_gram]
  apply mat3_ext <;> dsimp only
  · exact pauli_diag _ _ hi h2 dA
  · exact pauli_pair _ _ _ hi h2
  · rw [trace_dot_symmetric];exact pauli_pair _ _ _ hi h2
  · rw [trace_dot_symmetric];exact pauli_pair _ _ _ hi h2
  · exact pauli_diag _ _ hi h2 dB
  · exact pauli_pair _ _ _ hi h2
  · exact pauli_pair _ _ _ hi h2
  · rw [trace_dot_symmetric];exact pauli_pair _ _ _ hi h2
  · exact pauli_diag _ _ hi h2 dC

theorem orthogonal_product (A B : TraceMat3 K) (hA:orthogonal3 A) (hB:orthogonal3 B) :
    orthogonal3 (mat3Mul A B) := by
  unfold orthogonal3
  rw [orthogonal_factor_gram A B hA]
  exact hB

theorem orthogonal_transpose (A : TraceMat3 K) (hA:orthogonal3 A) :
    orthogonal3 (mat3Transpose A) := by
  unfold orthogonal3 mat3Gram
  rw [mat3_transpose_involutive]
  exact orthogonal_right_inverse A hA

theorem local_relative_frame_extract
    (X T O0 : TraceMat3 K) (hT:mat3Det T≠0) (hO0:orthogonal3 O0)
    (gram:mat3Gram X=mat3Gram T)
    (h2:(2:K)≠0)
    (hC : mat3Det (plusFrame (mat3Mul (mat3Transpose O0) (mat3Mul X (mat3Inv T))))≠0) :
    ∃a b c:K,let A:=skewFromThree a b c
      mat3Det (minusFrame A)≠0 ∧
      X=mat3Mul (mat3Mul O0 (cayley3 A)) T := by
  let O:=mat3Mul X (mat3Inv T)
  obtain ⟨hO,H⟩:=orthogonal_factor X T hT gram
  change orthogonal3 O at hO
  change X=mat3Mul O T at H
  let W:=mat3Mul (mat3Transpose O0) O
  have hw:orthogonal3 W := orthogonal_product _ _ (orthogonal_transpose O0 hO0) hO
  have U:mat3Det (plusFrame W)≠0 := hC
  let A:=inverseCayley3 W
  have skew:skew3 A := inverse_cayley_skew W hw U
  have E:A=skewFromThree A.b A.c A.f := skew_three_coordinates A skew h2
  obtain ⟨ha,C⟩:=cayley_inverse_reconstruction W U h2
  change mat3Det (minusFrame A)≠0 at ha
  change cayley3 A=W at C
  refine ⟨A.b,A.c,A.f,?_⟩
  rw [←E]
  refine ⟨ha,?_⟩
  rw [C]
  unfold W
  rw [←mat3_mul_assoc,orthogonal_right_inverse O0 hO0,mat3_one_left]
  exact H

/-- The reconstruction from arbitrary nine coordinates within a
pivot chart preserves all six relative trace targets. -/
theorem local_relative_frame_reconstruct
    (ι a b c p q r s t u : K) (O0 : TraceMat3 K) (α β δ : K)
    (hi:ι^2= -1) (h2:(2:K)≠0) (hO0:orthogonal3 O0)
    (hs0:s≠0) (ht0:t≠0)
    (hs:s^2=firstPivot a) (ht:t^2=secondPivot a b p s)
    (hu:u^2=thirdPivot a b c p q r s t)
    (hA:mat3Det (minusFrame (skewFromThree α β δ))≠0) :
    let X:=mat3Mul (mat3Mul O0 (cayley3 (skewFromThree α β δ))) (sixPivotFrame a b c p q r s t u)
    let A:=traceNode ι a (columnFirst X)
    let B:=traceNode ι b (columnSecond X)
    let C:=traceNode ι c (columnThird X)
    det A=1 ∧ det B=1 ∧ det C=1 ∧
      tr A=a ∧ tr B=b ∧ tr C=c ∧
      tr (matMul A (adjugate B))=p ∧ tr (matMul C (adjugate A))=q ∧ tr (matMul B (adjugate C))=r := by
  dsimp only
  let T:=sixPivotFrame a b c p q r s t u
  let O:=mat3Mul O0 (cayley3 (skewFromThree α β δ))
  let X:=mat3Mul O T
  have hO:orthogonal3 O:=orthogonal_product _ _ hO0
    (cayley_is_orthogonal _ (skew_from_three α β δ) hA)
  have Gram:mat3Gram X=sixGramMatrix a b c p q r :=
    (orthogonal_factor_gram O T hO).trans (six_pivot_gram a b c p q r s t u hs0 ht0 hs ht hu)
  let x:=columnFirst X
  let y:=columnSecond X
  let z:=columnThird X
  have E:mat3Gram (traceColumns x y z)=sixGramMatrix a b c p q r := by
    change mat3Gram (traceColumns (columnFirst X) (columnSecond X) (columnThird X))=_
    rw [columns_recover]
    exact Gram
  rw [trace_column_gram] at E
  have X0:=congrArg TraceMat3.a E
  have Y0:=congrArg TraceMat3.e E
  have Z0:=congrArg TraceMat3.i E
  have P0:=congrArg TraceMat3.b E
  have Q0:=congrArg TraceMat3.g E
  have R0:=congrArg TraceMat3.f E
  simp only [sixGramMatrix] at X0 Y0 Z0 P0 Q0 R0
  exact ⟨determinant_one_from_pivot ι a x hi h2 X0,determinant_one_from_pivot ι b y hi h2 Y0,
    determinant_one_from_pivot ι c z hi h2 Z0,trace_node_trace ι a x h2,trace_node_trace ι b y h2,
    trace_node_trace ι c z h2,pair_trace_from_pivot ι a b p x y hi h2 P0,
    pair_trace_from_pivot ι c a q z x hi h2 Q0,pair_trace_from_pivot ι b c r y z hi h2 R0⟩

#print axioms pauli_recovery
#print axioms actual_six_gram
#print axioms local_relative_frame_extract
#print axioms local_relative_frame_reconstruct
end LQG.SpinFoam.ClosedTransport
