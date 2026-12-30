import LQG.Geometry.FiniteLegLift
import LQG.Geometry.ALGauss

namespace LQG.Geometry.FiniteLegGauss
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite LQG.Geometry.ALGauss LQG.Geometry.FiniteLegLift
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (d : ι→Type) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]

theorem place_zero (i : ι) : place d i (0:Matrix (d i) (d i) ℂ)=0 := by
  ext a b; simp [place]
theorem place_sub (i : ι) (A B : Matrix (d i) (d i) ℂ) :
    place d i (A-B)=place d i A-place d i B := by
  ext a b
  simp only [place,Matrix.sub_apply]
  split_ifs <;> simp
theorem place_neg (i : ι) (A : Matrix (d i) (d i) ℂ) :
    place d i (-A)=-place d i A := by
  ext a b
  simp only [place,Matrix.neg_apply]
  split_ifs <;> simp
theorem place_smul (i : ι) (r : ℂ) (A : Matrix (d i) (d i) ℂ) :
    place d i (r • A)=r • place d i A := by
  ext a b
  simp only [place,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> simp

theorem place_mul (i : ι) (A B : Matrix (d i) (d i) ℂ) :
    place d i (A*B)=place d i A*place d i B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext a
  simp only [← mulVec_mulVec,action,Function.update_self,Function.update_idem]
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro c _
  ring

def lifted (P : ∀ i, Axis → Matrix (d i) (d i) ℂ) : Legs ι (LQG.Geometry.FiniteLegLift.Basis d) := fun i a => place d i (P i a)

theorem lift_rot (i : ι) (P : Axis→Matrix (d i) (d i) ℂ) (a b : Axis) :
 place d i (rot a b P) = rot a b (fun c=>place d i (P c)) := by
  cases a <;> cases b <;> simp [rot,place_smul,place_neg,place_zero]

theorem lift_su2 (P : ∀ i, Axis → Matrix (d i) (d i) ℂ)
    (h : ∀ i a b, br (P i a) (P i b)=rot a b (P i))
    (i : ι) (a b : Axis) :
    br (lifted d P i a) (lifted d P i b)=rot a b (lifted d P i) := by
  simp only [lifted,br,←place_mul,←place_sub]
  change place d i (br (P i a) (P i b))=_
  rw [h,lift_rot]
  rfl

theorem total_br (P : ∀ i, Axis → Matrix (d i) (d i) ℂ)
    (h : ∀ i a b, br (P i a) (P i b)=rot a b (P i))
    (i : ι) (a b : Axis) :
    br (∑ k, lifted d P k a) (lifted d P i b)=rot a b (lifted d P i) := by
  rw [br,Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · exact lift_su2 d P h i a b
  · intro k _ hk
    unfold lifted
    rw [commuting d k i hk,sub_self]
  · simp

theorem lift_hermitian (P : ∀ i, Axis → Matrix (d i) (d i) ℂ)
    (h : ∀ i a, (P i a)ᴴ=P i a) (i : ι) (a : Axis) :
    (lifted d P i a)ᴴ=lifted d P i a := herm_lift d i _ (h i a)

theorem lift_conjugate (P : ∀ i, Axis → Matrix (d i) (d i) ℂ)
    (r : Axis→ℝ)
    (h : ∀ i a, (P i a).map (starRingEnd ℂ)=((r a : ℝ):ℂ) • P i a)
    (i : ι) (a : Axis) :
    cjM (lifted d P i a)=((r a : ℝ):ℂ) • lifted d P i a := conjugate_lift d i _ _ (h i a)

theorem lifted_volume_closed (P : ∀ i, Axis → Matrix (d i) (d i) ℂ)
    (h : ∀ i a b, br (P i a) (P i b)=rot a b (P i))
    (S : Finset (Triple ι)) (w : Triple ι→ℝ) (v : LQG.Geometry.FiniteLegLift.Basis d→ℂ)
    (hv : gauss (lifted d P) v) :
    gauss (lifted d P) (raw (lifted d P) S w*ᵥv) :=
      total_preserves_closed _ _ _ (fun a i b=>total_br d P h i a b) v hv

#print axioms place_mul
#print axioms lift_su2
#print axioms total_br
#print axioms lift_hermitian
#print axioms lift_conjugate
#print axioms lifted_volume_closed
end
end LQG.Geometry.FiniteLegGauss
