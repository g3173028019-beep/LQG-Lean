import LQG.SpinFoam.MelonSaturationAlgebra

/-! The six true closed face transports are not independent SL₂
matrices. They arise from four relative frame transports; before
choosing projective eigenlines their oriented triangle products are
identity. This checked field-generic 2×2 matrix algebra also isolates
the exact trace pairing controlling joint parabolic degeneracy. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

def matMul (A B : Mat K) : Mat K :=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩

def matAdd (A B : Mat K) : Mat K := ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩
def matNeg (A : Mat K) : Mat K := ⟨-A.a,-A.b,-A.c,-A.d⟩
def matSub (A B : Mat K) : Mat K := matAdd A (matNeg B)
def matId : Mat K := scalarMat 1
def matZero : Mat K := scalarMat 0
def adjugate (A : Mat K) : Mat K := ⟨A.d,-A.b,-A.c,A.a⟩

theorem mat_ext {A B : Mat K} (ha : A.a=B.a) (hb : A.b=B.b)
    (hc : A.c=B.c) (hd : A.d=B.d) : A=B := by
  cases A
  cases B
  dsimp only at *
  simp only [ha,hb,hc,hd]

theorem mat_mul_assoc (A B C : Mat K) :
    matMul (matMul A B) C=matMul A (matMul B C) := by
  apply mat_ext <;> simp only [matMul] <;> grind

theorem mat_id_left (A : Mat K) : matMul matId A=A := by
  cases A;simp only [matMul,matId,scalarMat];congr <;> grind

theorem mat_id_right (A : Mat K) : matMul A matId=A := by
  cases A;simp only [matMul,matId,scalarMat];congr <;> grind

theorem determinant_product (A B : Mat K) : det (matMul A B)=det A*det B := by
  simp only [matMul,det];grind

theorem determinant_adjugate (A : Mat K) : det (adjugate A)=det A := by
  simp only [det,adjugate];grind

theorem adjugate_left_inverse (A : Mat K) (h : det A=1) :
    matMul (adjugate A) A=matId := by
  cases A
  simp only [matMul,adjugate,matId,scalarMat,det] at *
  congr <;> grind

theorem adjugate_right_inverse (A : Mat K) (h : det A=1) :
    matMul A (adjugate A)=matId := by
  cases A
  simp only [matMul,adjugate,matId,scalarMat,det] at *
  congr <;> grind

theorem matrix_prod_action (A B : Mat K) (z : Vec K) :
    applyMat (matMul A B) z=applyMat A (applyMat B z) := by
  apply Prod.ext <;> simp only [applyMat,matMul] <;> grind

theorem trace_product_swap (A B : Mat K) :
    tr (matMul A B)=tr (matMul B A) := by
  simp only [tr,matMul];grind

theorem trace_add (A B : Mat K) :
    tr (matAdd A B)=tr A+tr B := by
  simp only [tr,matAdd];grind

theorem relative_frame_triangle (A B C : Mat K)
    (hA : det A=1) (hB : det B=1) (hC : det C=1) :
    matMul (matMul (matMul A (adjugate B)) (matMul B (adjugate C)))
      (matMul C (adjugate A))=matId := by
  rw [mat_mul_assoc A (adjugate B) (matMul B (adjugate C)),
    ←mat_mul_assoc (adjugate B) B (adjugate C),adjugate_left_inverse B hB,mat_id_left]
  rw [mat_mul_assoc A (adjugate C) (matMul C (adjugate A)),
    ←mat_mul_assoc (adjugate C) C (adjugate A),adjugate_left_inverse C hC,mat_id_left,
    adjugate_right_inverse A hA]

theorem relative_frame_reverse (A B : Mat K) (hA : det A=1) (hB : det B=1) :
    matMul (matMul A (adjugate B)) (matMul B (adjugate A))=matId := by
  rw [mat_mul_assoc A (adjugate B) (matMul B (adjugate A)),
    ←mat_mul_assoc (adjugate B) B (adjugate A),adjugate_left_inverse B hB,
    mat_id_left,adjugate_right_inverse A hA]

def nilpotentPart (A : Mat K) : Mat K := shifted A 1

theorem trace_two_nilpotent (A : Mat K) (ht : tr A=2) (hd : det A=1) :
    (∀z:Vec K,applyMat (nilpotentPart A) (applyMat (nilpotentPart A) z)=(0,0)) ∧
      tr (nilpotentPart A)=0 ∧ det (nilpotentPart A)=0 := by
  have T : tr A=1+1 := by grind
  have D : det A=1*1 := by grind
  refine ⟨shifted_nilpotent_of_repeated A 1 T D,?_,?_⟩
  · simp only [nilpotentPart,tr,shifted] at *;grind
  · unfold nilpotentPart;rw [shifted_det];grind

theorem trace_relative_nilpotent_pair (A B : Mat K) (hA : tr A=2) (hB : tr B=2) :
    tr (matMul A (adjugate B))=2-tr (matMul (nilpotentPart A) (nilpotentPart B)) := by
  simp only [tr,matMul,adjugate,nilpotentPart,shifted] at *
  grind

/-- The trace formula in an arbitrary independent basis, with both
off-diagonal coefficients retained. -/
theorem trace_in_basis (M : Mat K) (z w : Vec K) (a b c d : K)
    (h : wedge z w≠0)
    (H0 : applyMat M z=combine z w a b)
    (H1 : applyMat M w=combine z w c d) :
    tr M=a+d := by
  have A:=congrArg Prod.fst H0
  have B:=congrArg Prod.snd H0
  have C:=congrArg Prod.fst H1
  have D:=congrArg Prod.snd H1
  simp only [applyMat,combine,vadd,smul] at A B C D
  have E : (tr M-a-d)*wedge z w=0 := by
    simp only [tr,wedge];grind
  rcases Field.of_mul_eq_zero E with F|F
  · grind
  · exact False.elim (h F)

theorem nilpotent_basis_of_nonzero (N : Mat K)
    (hn : N≠matZero) (h : ∀z:Vec K,applyMat N (applyMat N z)=(0,0)) :
    ∃z w:Vec K,wedge z w≠0 ∧ applyMat N z=(0,0) ∧ applyMat N w=z := by
  obtain ⟨w,hw⟩:=nonzero_image_of_nonzero_matrix N hn
  let z:=applyMat N w
  have hz:z≠(0,0) := hw
  have J : applyMat N z=(0,0) := h w
  refine ⟨z,w,?_,J,rfl⟩
  intro E
  obtain ⟨p,P⟩:=(wedge_dep z w hz).mp E
  have H:=congrArg (applyMat N) P
  rw [transport_linear_scale,J] at H
  apply hz
  change z=smul p (0,0) at H
  rw [H]
  apply Prod.ext <;> simp only [smul] <;> grind

theorem tracezero_nilpotents_common_line (N Q : Mat K) (hn : N≠matZero)
    (hN : ∀z:Vec K,applyMat N (applyMat N z)=(0,0))
    (hQ : ∀z:Vec K,applyMat Q (applyMat Q z)=(0,0))
    (h : tr (matMul N Q)=0) :
    ∃z:Vec K,z≠(0,0) ∧ applyMat N z=(0,0) ∧ applyMat Q z=(0,0) := by
  obtain ⟨z,w,hzw,Nz,Nw⟩:=nilpotent_basis_of_nonzero N hn hN
  have hz:z≠(0,0) := by
    intro H
    apply hzw
    rw [H];simp only [wedge];grind
  let a:=firstCoordinate z w (applyMat Q z)
  let b:=secondCoordinate z w (applyMat Q z)
  let c:=firstCoordinate z w (applyMat Q w)
  let d:=secondCoordinate z w (applyMat Q w)
  have R0 : applyMat Q z=combine z w a b := (basis_decompose z w _ hzw).symm
  have R1 : applyMat Q w=combine z w c d := (basis_decompose z w _ hzw).symm
  have T0 : applyMat (matMul N Q) z=combine z w b 0 := by
    rw [matrix_prod_action,R0]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have T1 : applyMat (matMul N Q) w=combine z w d 0 := by
    rw [matrix_prod_action,R1]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have trace := trace_in_basis (matMul N Q) z w b 0 d 0 hzw T0 T1
  have B : b=0 := by grind
  have Qz : applyMat Q z=smul a z := by
    rw [R0,B]
    apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
  have C:=hQ z
  rw [Qz,transport_linear_scale,Qz] at C
  have C0:=congrArg Prod.fst C
  have C1:=congrArg Prod.snd C
  simp only [smul] at C0 C1
  have A : a=0 := by
    by_cases A : a=0
    · exact A
    · exfalso
      apply hz
      apply Prod.ext
      · have E : a*(a*z.1)=0 := C0
        rcases Field.of_mul_eq_zero E with E|E
        · exact False.elim (A E)
        · exact (Field.of_mul_eq_zero E).resolve_left A
      · have E : a*(a*z.2)=0 := C1
        rcases Field.of_mul_eq_zero E with E|E
        · exact False.elim (A E)
        · exact (Field.of_mul_eq_zero E).resolve_left A
  refine ⟨z,hz,Nz,?_⟩
  rw [Qz,A]
  apply Prod.ext <;> simp only [smul] <;> grind

theorem positive_parabolic_pair_common_eigenline (A B : Mat K)
    (hA : tr A=2) (hB : tr B=2) (dA : det A=1) (dB : det B=1)
    (hn : A≠matId) (h : tr (matMul A (adjugate B))=2) :
    ∃z:Vec K,z≠(0,0) ∧ applyMat A z=z ∧ applyMat B z=z := by
  have NA := (trace_two_nilpotent A hA dA).1
  have NB := (trace_two_nilpotent B hB dB).1
  have D := trace_relative_nilpotent_pair A B hA hB
  have T : tr (matMul (nilpotentPart A) (nilpotentPart B))=0 := by grind
  have N0 : nilpotentPart A≠matZero := shifted_nonzero_of_noncentral A 1 hn
  obtain ⟨z,hz,Az,Bz⟩ := tracezero_nilpotents_common_line (nilpotentPart A)
    (nilpotentPart B) N0 NA NB T
  have AA:=shifted_transport A 1 z
  have BB:=shifted_transport B 1 z
  change applyMat (nilpotentPart A) z=_ at AA
  change applyMat (nilpotentPart B) z=_ at BB
  rw [Az] at AA
  rw [Bz] at BB
  refine ⟨z,hz,?_,?_⟩
  · have E:=congrArg Prod.fst AA
    have F:=congrArg Prod.snd AA
    apply Prod.ext <;> simp only [vsub,smul] at E F <;> grind
  · have E:=congrArg Prod.fst BB
    have F:=congrArg Prod.snd BB
    apply Prod.ext <;> simp only [vsub,smul] at E F <;> grind

#print axioms relative_frame_triangle
#print axioms trace_relative_nilpotent_pair
#print axioms tracezero_nilpotents_common_line
#print axioms positive_parabolic_pair_common_eigenline
end LQG.SpinFoam.ClosedTransport
