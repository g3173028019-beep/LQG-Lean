import LQG.SpinFoam.MelonMixedParabolicStrata

/-! Complete classification of the third non-root nilpotent once
one negative relative trace pair is selected. For opposite normalized
shears N,Q (trace NQ=4), the third nilpotent T has only the following
possibilities according to tr(NT),tr(QT) ∈ {0,4}:
(0,0) forces T=0; (0,4) forces T=N; (4,0) forces T=Q;
(4,4) gives the two mixed diagonal choices a²=-4.
Consequently a single negative pair forces the third node central,
and two negative pairs force the remaining pair to coincide.
This is a joint K4 degeneracy structure, not a generic assertion
about central phase resonance off the repeated-root trace locus. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem matrix_determined_by_basis (A B : Mat K) (z w : Vec K)
    (hzw : wedge z w≠0)
    (Hz : applyMat A z=applyMat B z) (Hw : applyMat A w=applyMat B w) : A=B := by
  have H (v : Vec K) : applyMat A v=applyMat B v := by
    let a:=firstCoordinate z w v
    let b:=secondCoordinate z w v
    have E : combine z w a b=v := basis_decompose z w v hzw
    rw [←E]
    unfold combine
    rw [transport_add,transport_add,transport_linear_scale,transport_linear_scale,
      transport_linear_scale,transport_linear_scale,Hz,Hw]
  have E0:=congrArg Prod.fst (H (1,0))
  have E1:=congrArg Prod.snd (H (1,0))
  have F0:=congrArg Prod.fst (H (0,1))
  have F1:=congrArg Prod.snd (H (0,1))
  simp only [applyMat] at E0 E1 F0 F1
  apply mat_ext <;> grind

theorem third_shear_trace_coordinates (N Q T : Mat K) (z w : Vec K)
    (hzw : wedge z w≠0)
    (Nz : applyMat N z=(0,0)) (Nw : applyMat N w=z)
    (Qz : applyMat Q z=smul 4 w) (Qw : applyMat Q w=(0,0))
    (h4 : (4:K)≠0) (hT : tr T=0)
    (sqT : ∀v:Vec K,applyMat T (applyMat T v)=(0,0))
    (b c : K) (Npair : tr (matMul N T)=b) (Qpair : tr (matMul Q T)=4*c) :
    ∃a:K,a^2+b*c=0 ∧
      applyMat T z=combine z w a b ∧ applyMat T w=combine z w c (-a) := by
  let a:=firstCoordinate z w (applyMat T z)
  let e:=secondCoordinate z w (applyMat T z)
  let f:=firstCoordinate z w (applyMat T w)
  let d:=secondCoordinate z w (applyMat T w)
  have R0:applyMat T z=combine z w a e := (basis_decompose z w _ hzw).symm
  have R1:applyMat T w=combine z w f d := (basis_decompose z w _ hzw).symm
  have S:=trace_in_basis T z w a e f d hzw R0 R1
  have D:d= -a := by grind
  have N0:applyMat (matMul N T) z=combine z w e 0 := by
    rw [matrix_prod_action,R0]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have N1:applyMat (matMul N T) w=combine z w d 0 := by
    rw [matrix_prod_action,R1]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have A:=trace_in_basis (matMul N T) z w e 0 d 0 hzw N0 N1
  have B:e=b := by grind
  have Q0:applyMat (matMul Q T) z=combine z w 0 (4*a) := by
    rw [matrix_prod_action,R0]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Qz,Qw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have Q1:applyMat (matMul Q T) w=combine z w 0 (4*f) := by
    rw [matrix_prod_action,R1]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Qz,Qw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have F:=trace_in_basis (matMul Q T) z w 0 (4*a) 0 (4*f) hzw Q0 Q1
  have C:f=c := by grind
  rw [B] at R0
  rw [C,D] at R1
  have J:=sqT z
  rw [R0] at J
  unfold combine at J
  rw [transport_add,transport_linear_scale,transport_linear_scale,R0,R1] at J
  have J0:=congrArg Prod.fst J
  have J1:=congrArg Prod.snd J
  simp only [combine,vadd,smul] at J0 J1
  have H:a^2+b*c=0 := by
    by_cases H:a^2+b*c=0
    · exact H
    · exfalso
      have E0:(a^2+b*c)*z.1=0 := by grind
      have E1:(a^2+b*c)*z.2=0 := by grind
      have Z:z=(0,0) := Prod.ext ((Field.of_mul_eq_zero E0).resolve_left H)
        ((Field.of_mul_eq_zero E1).resolve_left H)
      apply hzw
      rw [Z]
      unfold wedge
      grind
  exact ⟨a,H,R0,R1⟩

theorem zero_square_eq_zero (a : K) (h : a^2=0) : a=0 := by
  have E:a*a=0 := by grind
  exact (Field.of_mul_eq_zero E).elim id id

theorem third_pair_table (N Q T : Mat K)
    (N0 : N≠matZero)
    (sqN : ∀v:Vec K,applyMat N (applyMat N v)=(0,0))
    (sqQ : ∀v:Vec K,applyMat Q (applyMat Q v)=(0,0))
    (sqT : ∀v:Vec K,applyMat T (applyMat T v)=(0,0))
    (hT : tr T=0) (h4 : (4:K)≠0) (NQ : tr (matMul N Q)=4) :
    ((tr (matMul N T)=0 ∧ tr (matMul Q T)=0)→T=matZero) ∧
    ((tr (matMul N T)=0 ∧ tr (matMul Q T)=4)→T=N) ∧
    ((tr (matMul N T)=4 ∧ tr (matMul Q T)=0)→T=Q) := by
  obtain ⟨z,w,hzw,Nz,Nw,Qz,Qw⟩:=opposite_shear_basis N Q N0 sqN sqQ h4 NQ
  have R (b c : K) (Npair : tr (matMul N T)=b) (Qpair : tr (matMul Q T)=4*c) :
      ∃a:K,a^2+b*c=0 ∧ applyMat T z=combine z w a b ∧ applyMat T w=combine z w c (-a) :=
    third_shear_trace_coordinates N Q T z w hzw Nz Nw Qz Qw h4 hT sqT b c Npair Qpair
  refine ⟨?_,?_,?_⟩
  · rintro ⟨P,Q'⟩
    obtain ⟨a,H,Tz,Tw⟩:=R 0 0 P (by grind)
    have A:a=0 := zero_square_eq_zero a (by grind)
    rw [A] at Tz Tw
    apply matrix_determined_by_basis T matZero z w hzw
    · rw [Tz];apply Prod.ext <;> simp only [combine,vadd,smul,applyMat,matZero,scalarMat] <;> grind
    · rw [Tw];apply Prod.ext <;> simp only [combine,vadd,smul,applyMat,matZero,scalarMat] <;> grind
  · rintro ⟨P,Q'⟩
    obtain ⟨a,H,Tz,Tw⟩:=R 0 1 P (by grind)
    have A:a=0 := zero_square_eq_zero a (by grind)
    rw [A] at Tz Tw
    apply matrix_determined_by_basis T N z w hzw
    · rw [Tz,Nz];apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
    · rw [Tw,Nw];apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
  · rintro ⟨P,Q'⟩
    obtain ⟨a,H,Tz,Tw⟩:=R 4 0 P (by grind)
    have A:a=0 := zero_square_eq_zero a (by grind)
    rw [A] at Tz Tw
    apply matrix_determined_by_basis T Q z w hzw
    · rw [Tz,Qz];apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
    · rw [Tw,Qw];apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind

#print axioms matrix_determined_by_basis
#print axioms third_shear_trace_coordinates
#print axioms third_pair_table
end LQG.SpinFoam.ClosedTransport
