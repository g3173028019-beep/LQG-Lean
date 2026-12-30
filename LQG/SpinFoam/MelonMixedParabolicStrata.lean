import LQG.SpinFoam.MelonJointParabolicStratum

/-! The mixed-sign simultaneous repeated-eigenvalue stratum is not
automatically a common unipotent-line geometry. Normalize a node and
central signs so the remaining node matrices all have trace +2.
Then each difference trace ±2 means its two nilpotent parts have
trace product 0 or 4. For a negative difference trace, find a
simultaneous basis in which the two nilpotents are the opposite
unit and four-valued rank-one shears. A third nilpotent having
negative relative trace to both is restricted to a two-fold
diagonal choice (a²=-4), not a freely moving third eigenline. -/
namespace LQG.SpinFoam.ClosedTransport
open Lean.Grind
variable {K : Type} [Field K]

theorem opposite_shear_basis (N Q : Mat K) (hN0 : N≠matZero)
    (hN : ∀z:Vec K,applyMat N (applyMat N z)=(0,0))
    (hQ : ∀z:Vec K,applyMat Q (applyMat Q z)=(0,0))
    (h4 : (4:K)≠0) (h : tr (matMul N Q)=4) :
    ∃z w:Vec K,wedge z w≠0 ∧
      applyMat N z=(0,0) ∧ applyMat N w=z ∧
      applyMat Q z=smul 4 w ∧ applyMat Q w=(0,0) := by
  obtain ⟨z,w0,hzw,Nz,Nw⟩:=nilpotent_basis_of_nonzero N hN0 hN
  let a:=firstCoordinate z w0 (applyMat Q z)
  let b:=secondCoordinate z w0 (applyMat Q z)
  let c:=firstCoordinate z w0 (applyMat Q w0)
  let d:=secondCoordinate z w0 (applyMat Q w0)
  have Q0 : applyMat Q z=combine z w0 a b := (basis_decompose z w0 _ hzw).symm
  have Q1 : applyMat Q w0=combine z w0 c d := (basis_decompose z w0 _ hzw).symm
  have T0 : applyMat (matMul N Q) z=combine z w0 b 0 := by
    rw [matrix_prod_action,Q0]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have T1 : applyMat (matMul N Q) w0=combine z w0 d 0 := by
    rw [matrix_prod_action,Q1]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have T:=trace_in_basis (matMul N Q) z w0 b 0 d 0 hzw T0 T1
  have B : b=4 := by grind
  rw [B] at Q0
  let w:=smul (4⁻¹:K) (applyMat Q z)
  have Qz : applyMat Q z=smul 4 w := by
    unfold w
    apply Prod.ext <;> simp only [smul] <;> grind
  have Qw : applyMat Q w=(0,0) := by
    unfold w
    rw [transport_linear_scale,hQ]
    apply Prod.ext <;> simp only [smul] <;> grind
  have W : w=combine z w0 (a/4) 1 := by
    unfold w
    rw [Q0]
    apply Prod.ext <;> simp only [combine,vadd,smul] <;> grind
  have hW : wedge z w≠0 := by
    intro H
    rw [W] at H
    have E : wedge z (combine z w0 (a/4) 1)=wedge z w0 := by
      simp only [combine,vadd,smul,wedge];grind
    rw [E] at H
    exact hzw H
  have Nw' : applyMat N w=z := by
    rw [W]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  exact ⟨z,w,hW,Nz,Nw',Qz,Qw⟩

theorem third_opposite_shear_coordinates (N Q T : Mat K) (z w : Vec K)
    (hzw : wedge z w≠0)
    (Nz : applyMat N z=(0,0)) (Nw : applyMat N w=z)
    (Qz : applyMat Q z=smul 4 w) (Qw : applyMat Q w=(0,0))
    (h4 : (4:K)≠0)
    (trT : tr T=0)
    (hT : ∀z:Vec K,applyMat T (applyMat T z)=(0,0))
    (hN : tr (matMul N T)=4) (hQ : tr (matMul Q T)=4) :
    ∃a:K,a^2= -4 ∧
      applyMat T z=combine z w a 4 ∧ applyMat T w=combine z w 1 (-a) := by
  let a:=firstCoordinate z w (applyMat T z)
  let b:=secondCoordinate z w (applyMat T z)
  let c:=firstCoordinate z w (applyMat T w)
  let d:=secondCoordinate z w (applyMat T w)
  have T0 : applyMat T z=combine z w a b := (basis_decompose z w _ hzw).symm
  have T1 : applyMat T w=combine z w c d := (basis_decompose z w _ hzw).symm
  have trace := trace_in_basis T z w a b c d hzw T0 T1
  have D : d= -a := by grind
  have N0 : applyMat (matMul N T) z=combine z w b 0 := by
    rw [matrix_prod_action,T0]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have N1 : applyMat (matMul N T) w=combine z w d 0 := by
    rw [matrix_prod_action,T1]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Nz,Nw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have NT:=trace_in_basis (matMul N T) z w b 0 d 0 hzw N0 N1
  have B : b=4 := by grind
  have Q0 : applyMat (matMul Q T) z=combine z w 0 (4*a) := by
    rw [matrix_prod_action,T0]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Qz,Qw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have Q1 : applyMat (matMul Q T) w=combine z w 0 (4*c) := by
    rw [matrix_prod_action,T1]
    unfold combine
    rw [transport_add,transport_linear_scale,transport_linear_scale,Qz,Qw]
    apply Prod.ext <;> simp only [vadd,smul] <;> grind
  have QT:=trace_in_basis (matMul Q T) z w 0 (4*a) 0 (4*c) hzw Q0 Q1
  have C : c=1 := by grind
  rw [B] at T0
  rw [C,D] at T1
  have E := hT z
  rw [T0] at E
  unfold combine at E
  rw [transport_add,transport_linear_scale,transport_linear_scale,T0,T1] at E
  have A0:=congrArg Prod.fst E
  have A1:=congrArg Prod.snd E
  simp only [combine,vadd,smul] at A0 A1
  have H : a*a+4=0 := by
    by_cases H : a*a+4=0
    · exact H
    · exfalso
      have H0 : (a*a+4)*z.1=0 := by grind
      have H1 : (a*a+4)*z.2=0 := by grind
      have Z : z=(0,0) := Prod.ext
        ((Field.of_mul_eq_zero H0).resolve_left H) ((Field.of_mul_eq_zero H1).resolve_left H)
      apply hzw
      rw [Z];unfold wedge;grind
  exact ⟨a,by grind,T0,T1⟩

theorem mixed_three_negative_pairs (A B C : Mat K)
    (trA : tr A=2) (trB : tr B=2) (trC : tr C=2)
    (dA : det A=1) (dB : det B=1) (dC : det C=1)
    (h4 : (4:K)≠0)
    (AB : tr (matMul A (adjugate B))= -2)
    (AC : tr (matMul A (adjugate C))= -2)
    (BC : tr (matMul B (adjugate C))= -2) :
    ∃z w:Vec K,∃a:K,wedge z w≠0 ∧ a^2= -4 ∧
      applyMat (nilpotentPart A) z=(0,0) ∧ applyMat (nilpotentPart A) w=z ∧
      applyMat (nilpotentPart B) z=smul 4 w ∧ applyMat (nilpotentPart B) w=(0,0) ∧
      applyMat (nilpotentPart C) z=combine z w a 4 ∧
      applyMat (nilpotentPart C) w=combine z w 1 (-a) := by
  have NAB:=trace_relative_nilpotent_pair A B trA trB
  have NAC:=trace_relative_nilpotent_pair A C trA trC
  have NBC:=trace_relative_nilpotent_pair B C trB trC
  have T1 : tr (matMul (nilpotentPart A) (nilpotentPart B))=4 := by grind
  have T2 : tr (matMul (nilpotentPart A) (nilpotentPart C))=4 := by grind
  have T3 : tr (matMul (nilpotentPart B) (nilpotentPart C))=4 := by grind
  have N0 : nilpotentPart A≠matZero := by
    intro E
    rw [E] at T1
    simp only [tr,matMul,matZero,scalarMat] at T1
    apply h4;grind
  have NA:=(trace_two_nilpotent A trA dA).1
  have NB:=(trace_two_nilpotent B trB dB).1
  have NC:=(trace_two_nilpotent C trC dC).1
  have TC:=(trace_two_nilpotent C trC dC).2.1
  obtain ⟨z,w,hzw,Nz,Nw,Qz,Qw⟩ :=
    opposite_shear_basis (nilpotentPart A) (nilpotentPart B) N0 NA NB h4 T1
  obtain ⟨a,Ha,Tz,Tw⟩ :=
    third_opposite_shear_coordinates (nilpotentPart A) (nilpotentPart B) (nilpotentPart C)
      z w hzw Nz Nw Qz Qw h4 TC NC T2 T3
  exact ⟨z,w,a,hzw,Ha,Nz,Nw,Qz,Qw,Tz,Tw⟩

theorem two_diagonal_choices (a ι : K) (H : a^2= -4) (I : ι^2= -1) :
    a=2*ι ∨ a= -(2*ι) := by
  have E : (a-2*ι)*(a+2*ι)=0 := by grind
  rcases Field.of_mul_eq_zero E with E|E
  · exact Or.inl (by grind)
  · exact Or.inr (by grind)

#print axioms opposite_shear_basis
#print axioms third_opposite_shear_coordinates
#print axioms mixed_three_negative_pairs
#print axioms two_diagonal_choices
end LQG.SpinFoam.ClosedTransport
