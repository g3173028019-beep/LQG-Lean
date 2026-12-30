import LQG.Geometry.ALGauss

namespace LQG.Geometry.GeneralGraspCasimir
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite LQG.Geometry.ALGauss
variable {ι m : Type} [Fintype m] [DecidableEq m]
def dot (A B : Axis → Mat m) := A .x*B .x+A .y*B .y+A .z*B .z
def cas (A : Axis → Mat m) := dot A A
def pairCas (A B : Axis → Mat m) := cas (fun a => A a+B a)

theorem br_add_l (A B C : Mat m) : br (A+B) C=br A C+br B C := by unfold br; noncomm_ring
theorem br_smul_l (r : ℂ) (A B : Mat m) : br (r • A) B=r • br A B := by
  simp [br,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem mixed_br (A B D C : Mat m)
    (hAC : A*C=C*A) (hAD : A*D=D*A) (hBC : B*C=C*B) :
     br (A*B) (D*C)= A*(br B D)*C := by
  have hh : (D*C)*(A*B)=A*(D*B)*C := by
    calc
      _ = D*(C*A)*B := by noncomm_ring
      _ = D*(A*C)*B := by rw [hAC]
      _ = (D*A)*(C*B) := by noncomm_ring
      _ = (A*D)*(B*C) := by rw [hAD,hBC]
      _ = _ := by noncomm_ring
  unfold br
  rw [hh]
  noncomm_ring

theorem dot_grasp (J : Legs ι m) (t : Triple ι) (hd : distinct t)
    (hcomm : ∀ i k, i≠k → ∀ a b, J i a * J k b=J k b*J i a)
    (hLie : ∀ i a b, br (J i a) (J i b)=rot a b (J i)) :
    br (dot (J t.1) (J t.2.1)) (dot (J t.2.1) (J t.2.2)) =
    -(Complex.I • grasp J t) := by
  have hh (a b : Axis) :
    br (J t.1 a * J t.2.1 a) (J t.2.1 b*J t.2.2 b) =
    J t.1 a * rot a b (J t.2.1)*J t.2.2 b := by
    rw [mixed_br _ _ _ _ (hcomm _ _ hd.2.1 _ _) (hcomm _ _ hd.1 _ _) (hcomm _ _ hd.2.2 _ _),hLie]
  simp only [dot,br_add,br_add_l,hh,rot,grasp,neg_mul,mul_neg,
      zero_mul,mul_zero,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,zero_add,add_zero]
  abel

theorem pair_decompose (A B : Axis → Mat m) (h : ∀ a, A a*B a=B a*A a) :
 pairCas A B=cas A+cas B+(2:ℂ) • dot A B := by
  simp [pairCas,cas,dot,add_mul,mul_add,← h,smul_add,two_smul]
  abel

theorem br_scalar_left (r : ℂ) (A : Mat m) :
    br (r • (1:Mat m)) A = 0 := by simp [br,mul_smul_comm,smul_mul_assoc]
theorem br_scalar_right (r : ℂ) (A : Mat m) :
    br A (r • (1:Mat m))=0 := by simp [br,mul_smul_comm,smul_mul_assoc]

theorem casimir_grasp (J : Legs ι m) (t : Triple ι) (hd : distinct t)
    (hcomm : ∀ i k, i≠k → ∀ a b, J i a * J k b=J k b*J i a)
    (hLie : ∀ i a b, br (J i a) (J i b)=rot a b (J i))
    (c : ι→ℂ) (hc : ∀ i, cas (J i)=c i • (1:Mat m)) :
    (Complex.I/4) • br (pairCas (J t.1) (J t.2.1)) (pairCas (J t.2.1) (J t.2.2)) = grasp J t := by
  rw [pair_decompose _ _ (fun a=>hcomm _ _ hd.1 _ _),
      pair_decompose _ _ (fun a=>hcomm _ _ hd.2.2 _ _)]
  simp only [hc,br_add,br_add_l,br_smul,br_smul_l,br_scalar_left,br_scalar_right,
      smul_zero,zero_add,add_zero,dot_grasp J t hd hcomm hLie,
      smul_neg,smul_smul]
  have hleft (A : Mat m) : br 1 A=0 := by simp [br]
  have hright (A : Mat m) : br A 1=0 := by simp [br]
  simp only [hleft,hright,smul_zero,zero_add,add_zero,smul_smul]
  have hh : Complex.I/4*(2:ℂ)*(-(2*Complex.I))=1 := by
    linear_combination -Complex.I_sq
  rw [← neg_smul,smul_smul,hh,one_smul]

#print axioms mixed_br
#print axioms dot_grasp
#print axioms pair_decompose
#print axioms casimir_grasp
end
end LQG.Geometry.GeneralGraspCasimir
