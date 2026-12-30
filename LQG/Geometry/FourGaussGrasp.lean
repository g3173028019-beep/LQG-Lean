import LQG.Geometry.GeneralGraspCasimir
import LQG.Geometry.ActualAL

namespace LQG.Geometry.FourGaussGrasp
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ALGauss LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir (dot)
variable {m:Type} [Fintype m] [DecidableEq m]

def W (A B C:Axis→Mat m) : Mat m :=
  A .x*B .y*C .z + A .y*B .z*C .x + A .z*B .x*C .y -
  A .x*B .z*C .y - A .z*B .y*C .x - A .y*B .x*C .z

theorem swap_last (A B C:Axis→Mat m) (h:∀ a b,B a*C b=C b*B a) :
    W A C B = -W A B C := by
  have hh (a b c:Axis) : A a*C b*B c=A a*B c*C b := by rw [mul_assoc,←h c b,←mul_assoc]
  simp only [W,hh]
  abel

theorem swap_first (A B C:Axis→Mat m) (h:∀ a b,A a*B b=B b*A a) :
    W B A C=-W A B C := by
  have hh (a b c:Axis) : B b*A a*C c=A a*B b*C c := by rw [←h a b]
  simp only [W,hh]
  abel

theorem repeat_first (A B:Axis→Mat m) (h:∀ a b,A a*B b=B b*A a)
    (hA:∀ a b,br (A a) (A b)=rot a b A) : W A B A=-(Complex.I • dot A B) := by
  have hh (a b c:Axis) : A a*B b*A c=A a*A c*B b := by rw [mul_assoc,←h c b,←mul_assoc]
  calc
    _ = br (A .z) (A .y)*B .x + br (A .x) (A .z)*B .y + br (A .y) (A .x)*B .z := by
      simp only [W,hh,br,sub_mul]; abel
    _ = _ := by
      simp only [hA,rot,dot,neg_mul,smul_mul_assoc,smul_add]; abel

theorem repeat_second (A B:Axis→Mat m) (hB:∀ a b,br (B a) (B b)=rot a b B) :
    W A B B=Complex.I • dot A B := by
  calc
    _ = A .x*br (B .y) (B .z)+A .y*br (B .z) (B .x)+A .z*br (B .x) (B .y) := by
      simp only [W,br,mul_sub,←mul_assoc]; abel
    _ = _ := by simp only [hB,rot,dot,mul_smul_comm,smul_add]

theorem repeat_cancel (A B:Axis→Mat m) (h:∀ a b,A a*B b=B b*A a)
    (hA:∀ a b,br (A a) (A b)=rot a b A) (hB:∀ a b,br (B a) (B b)=rot a b B) :
    W A B A+W A B B=0 := by rw [repeat_first A B h hA,repeat_second A B hB]; simp

theorem total_linearity (A B C D F G:Axis→Mat m) :
    W A B (fun a=>C a+D a+F a+G a)=W A B C+W A B D+W A B F+W A B G := by
  simp only [W,mul_add]; abel

theorem total_annihilate (A B C:Axis→Mat m) (v:m→ℂ) (h:∀ a,C a*ᵥv=0) : W A B C*ᵥv=0 := by
  simp only [W,add_mulVec,sub_mulVec,←mulVec_mulVec,h,mulVec_zero,add_zero,sub_zero]

def Q4 (J:Legs (Fin 4) m) (v:m→ℂ) (i j k:Fin 4) := W (J i) (J j) (J k)*ᵥv

theorem four_relations (J:Legs (Fin 4) m) (v:m→ℂ) (hv:gauss J v)
    (hcomm:∀ i j,i≠j→∀ a b,J i a*J j b=J j b*J i a)
    (hLie:∀ i a b,br (J i a) (J i b)=rot a b (J i)) :
    Q4 J v 0 1 3 = -Q4 J v 0 1 2 ∧
    Q4 J v 0 2 3 = Q4 J v 0 1 2 ∧
    Q4 J v 1 2 3 = -Q4 J v 0 1 2 := by
  let q := Q4 J v
  have hs (a:Axis) : (J 0 a+J 1 a+J 2 a+J 3 a)*ᵥv=0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hv a
  have hsum (i j:Fin 4) : q i j 0+q i j 1+q i j 2+q i j 3=0 := by
    have h := total_annihilate (J i) (J j) (fun a=>J 0 a+J 1 a+J 2 a+J 3 a) v hs
    rw [total_linearity,add_mulVec,add_mulVec,add_mulVec] at h
    exact h
  have hrep (i j:Fin 4) (hij:i≠j) : q i j i+q i j j=0 := by
    change W (J i) (J j) (J i)*ᵥv + W (J i) (J j) (J j)*ᵥv=0
    rw [←add_mulVec,repeat_cancel _ _ (hcomm i j hij) (hLie i) (hLie j),zero_mulVec]
  have hlast (i j k:Fin 4) (hjk:j≠k) : q i k j= -q i j k := by
    change W (J i) (J k) (J j)*ᵥv=-(W (J i) (J j) (J k)*ᵥv)
    rw [swap_last _ _ _ (hcomm j k hjk),neg_mulVec]
  have hfirst (i j k:Fin 4) (hij:i≠j) : q j i k= -q i j k := by
    change W (J j) (J i) (J k)*ᵥv=-(W (J i) (J j) (J k)*ᵥv)
    rw [swap_first _ _ _ (hcomm i j hij),neg_mulVec]
  have h01 : q 0 1 2+q 0 1 3=0 := by
    have h:=hsum 0 1
    rw [hrep 0 1 (by decide),zero_add] at h
    exact h
  have h02 : q 0 2 1+q 0 2 3=0 := by
    calc
      _ = (q 0 2 0+q 0 2 1+q 0 2 2+q 0 2 3)-(q 0 2 0+q 0 2 2) := by abel
      _ = _ := by rw [hsum,hrep 0 2 (by decide),sub_zero]
  have h12 : q 1 2 0+q 1 2 3=0 := by
    calc
      _ = (q 1 2 0+q 1 2 1+q 1 2 2+q 1 2 3)-(q 1 2 1+q 1 2 2) := by abel
      _ = _ := by rw [hsum,hrep 1 2 (by decide),sub_zero]
  have cyc : q 1 2 0=q 0 1 2 := by rw [hlast 1 0 2 (by decide),hfirst 0 1 2 (by decide),neg_neg]
  rw [hlast 0 1 2 (by decide)] at h02
  rw [cyc] at h12
  change q 0 1 3 = -q 0 1 2 ∧ q 0 2 3=q 0 1 2 ∧ q 1 2 3= -q 0 1 2
  exact ⟨add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using h01),
    sub_eq_zero.mp (by simpa only [sub_eq_add_neg,add_comm] using h02),
    add_eq_zero_iff_eq_neg.mp (by simpa only [add_comm] using h12)⟩

theorem actual_four_relations (n:Fin 4→ℕ) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    grasp (geomLegs n) (0,1,3)*ᵥv = -(grasp (geomLegs n) (0,1,2)*ᵥv) ∧
    grasp (geomLegs n) (0,2,3)*ᵥv = grasp (geomLegs n) (0,1,2)*ᵥv ∧
    grasp (geomLegs n) (1,2,3)*ᵥv = -(grasp (geomLegs n) (0,1,2)*ᵥv) := by
  exact four_relations (geomLegs n) v hv (legs_commute n)
    (fun i a b=>LQG.Geometry.FiniteLegGauss.lift_su2 (dim n) (fun k=>LQG.Geometry.SpinParity.localSpin (n k))
      (fun k=>local_lie (n k)) i a b)

#print axioms repeat_cancel
#print axioms four_relations
#print axioms actual_four_relations
end
end LQG.Geometry.FourGaussGrasp
