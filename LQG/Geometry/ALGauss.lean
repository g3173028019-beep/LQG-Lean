import LQG.Geometry.ALFinite

namespace LQG.Geometry.ALGauss
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite
variable {ι m : Type} [Fintype m] [DecidableEq m]
def br (A B : Mat m) := A*B-B*A

theorem br_add (A B C : Mat m) : br A (B+C)=br A B+br A C := by unfold br; noncomm_ring
theorem br_sub (A B C : Mat m) : br A (B-C)=br A B-br A C := by unfold br; noncomm_ring
theorem br_mul3 (A B C D : Mat m) :
 br A (B*C*D)=(br A B)*C*D+B*(br A C)*D+B*C*(br A D) := by unfold br; noncomm_ring

def rot (a b : Axis) (X : Axis → Mat m) : Mat m :=
 match a,b with
 | .x,.y => Complex.I • X .z
 | .y,.z => Complex.I • X .x
 | .z,.x => Complex.I • X .y
 | .y,.x => -(Complex.I • X .z)
 | .z,.y => -(Complex.I • X .x)
 | .x,.z => -(Complex.I • X .y)
 | _,_ => 0

theorem invariant_grasp (J : Legs ι m) (t : Triple ι) (G : Axis → Mat m)
    (h : ∀ a i b, br (G a) (J i b)=rot a b (J i)) (a : Axis) :
    br (G a) (grasp J t)=0 := by
  cases a <;> simp only [grasp,br_add,br_sub,br_mul3,h,rot,neg_mul,mul_neg,
    zero_mul,mul_zero,smul_mul_assoc,mul_smul_comm,neg_zero,zero_add,add_zero] <;> abel

theorem br_smul (A B : Mat m) (r : ℂ) : br A (r • B)=r • br A B := by
  simp [br,mul_smul_comm,smul_mul_assoc,smul_sub]

theorem br_sum (A : Mat m) (S : Finset (Triple ι)) (f : Triple ι → Mat m) :
    br A (∑ t ∈ S, f t)=∑ t ∈ S, br A (f t) := by
  simp only [br,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
theorem raw_invariant (J : Legs ι m) (G : Axis → Mat m)
    (h : ∀ a i b, br (G a) (J i b)=rot a b (J i))
    (S : Finset (Triple ι)) (w : Triple ι → ℝ) (a : Axis) :
    br (G a) (raw J S w)=0 := by
  simp only [raw,br_sum,br_smul,invariant_grasp J _ G h,smul_zero,Finset.sum_const_zero]

variable [Fintype ι]
theorem total_preserves_closed (J : Legs ι m) (S : Finset (Triple ι)) (w : Triple ι → ℝ)
    (h : ∀ a i b, br (∑ k, J k a) (J i b)=rot a b (J i))
    (v : m→ℂ) (hv : gauss J v) :
    gauss J (raw J S w*ᵥv) := by
  intro a
  have hc := raw_invariant J (fun b => ∑ k, J k b) h S w a
  rw [br,sub_eq_zero] at hc
  rw [mulVec_mulVec,hc,← mulVec_mulVec,hv a,mulVec_zero]

#print axioms invariant_grasp
#print axioms raw_invariant
#print axioms total_preserves_closed
end
end LQG.Geometry.ALGauss
