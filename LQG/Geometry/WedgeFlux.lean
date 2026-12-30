import LQG.Geometry.AngleMatrix

namespace LQG.Geometry.WedgeFlux
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.ALFinite LQG.Geometry.ALGauss LQG.Geometry.ActualAL
open LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
open LQG.Geometry.AngleMatrix (cas_nonneg)
variable {m:Type} [Fintype m] [DecidableEq m]

def crossOp (A B:Axis→Mat m) : Axis→Mat m
  | .x=>A .y*B .z-A .z*B .y
  | .y=>A .z*B .x-A .x*B .z
  | .z=>A .x*B .y-A .y*B .x

theorem cross_herm (A B:Axis→Mat m) (ha:∀ a,(A a)ᴴ=A a) (hb:∀ a,(B a)ᴴ=B a)
    (hc:∀ a b,A a*B b=B b*A a) (a:Axis) : (crossOp A B a)ᴴ=crossOp A B a := by
  have h (b c:Axis) : (A b*B c)ᴴ=A b*B c := by rw [conjTranspose_mul,ha,hb,←hc]
  cases a <;> simp only [crossOp,conjTranspose_sub,h]

theorem cross_norm_identity (A B:Axis→Mat m) (hc:∀ a b,A a*B b=B b*A a)
    (ha:∀ a b,br (A a) (A b)=rot a b A) (hb:∀ a b,br (B a) (B b)=rot a b B) :
    cas (crossOp A B)=cas A*cas B-dot A B*dot A B-dot A B := by
  have order (a b c d:Axis) : (A a*B b)*(A c*B d)=(A a*A c)*(B b*B d) := by
    calc
      _ = A a*(B b*A c)*B d := by noncomm_ring
      _ = A a*(A c*B b)*B d := by rw [←hc c b]
      _ = _ := by noncomm_ring
  have intermediate : cas (crossOp A B)=cas A*cas B-dot A B*dot A B+
      (br (A .x) (A .y)*br (B .x) (B .y)+br (A .y) (A .z)*br (B .y) (B .z)+br (A .z) (A .x)*br (B .z) (B .x)) := by
    simp only [cas,dot,crossOp,br,sub_mul,mul_sub,add_mul,mul_add,order]
    abel
  rw [intermediate]
  have hI : Complex.I*Complex.I=(-1:ℂ) := by linear_combination Complex.I_sq
  simp only [ha,hb,rot,smul_mul_assoc,mul_smul_comm,smul_smul,hI,neg_smul,one_smul,dot]
  abel

theorem br_product (G A B:Mat m) : br G (A*B)=br G A*B+A*br G B := by unfold br; noncomm_ring

theorem dot_invariant (A B G:Axis→Mat m)
    (ha:∀ a b,br (G a) (A b)=rot a b A) (hb:∀ a b,br (G a) (B b)=rot a b B) (a:Axis) :
    br (G a) (dot A B)=0 := by
  cases a <;>simp only [dot,br_add,br_product,ha,hb,rot,neg_mul,mul_neg,
    zero_mul,mul_zero,smul_mul_assoc,mul_smul_comm,zero_add,add_zero] <;>abel

variable {ι:Type} [Fintype ι] [DecidableEq ι]
def normSquared (n:ι→ℕ) (i j:ι) := cas (crossOp (geomLegs n i) (geomLegs n j))

theorem actual_norm_nonneg (n:ι→ℕ) (i j:ι) (hij:i≠j) : 0≤normSquared n i j :=
  cas_nonneg _ (cross_herm _ _ (legs_herm n i) (legs_herm n j) (legs_commute n i j hij))

theorem actual_norm_identity (n:ι→ℕ) (i j:ι) (hij:i≠j) :
    normSquared n i j=cas (geomLegs n i)*cas (geomLegs n j)-dot (geomLegs n i) (geomLegs n j)*dot (geomLegs n i) (geomLegs n j)-dot (geomLegs n i) (geomLegs n j) :=
  cross_norm_identity _ _ (legs_commute n i j hij) (geom_leg_lie n i) (geom_leg_lie n j)

theorem norm_commutes (n:ι→ℕ) (i j:ι) (hij:i≠j) (a:Axis) : Commute (normSquared n i j) (∑ k,geomLegs n k a) := by
  let G (b:Axis) := ∑ k,geomLegs n k b
  have h (k:ι) (b c:Axis) : br (G b) (geomLegs n k c)=rot b c (geomLegs n k) :=
    LQG.Geometry.FiniteLegGauss.total_br (dim n) (fun l=>LQG.Geometry.SpinParity.localSpin (n l)) (fun l=>local_lie (n l)) k b c
  have hD := dot_invariant (geomLegs n i) (geomLegs n j) G (h i) (h j) a
  have hA := dot_invariant (geomLegs n i) (geomLegs n i) G (h i) (h i) a
  have hB := dot_invariant (geomLegs n j) (geomLegs n j) G (h j) (h j) a
  have hh : br (G a) (normSquared n i j)=0 := by
    rw [actual_norm_identity n i j hij]
    simp only [cas,br_sub,br_product,hD,hA,hB,zero_mul,mul_zero,zero_add,sub_zero]
  exact (sub_eq_zero.mp hh).symm

theorem norm_gauss (n:ι→ℕ) (i j:ι) (hij:i≠j) (v:SpinBasis n→ℂ) (hv:gauss (geomLegs n) v) :
    gauss (geomLegs n) (normSquared n i j*ᵥv) := by
  intro a
  rw [mulVec_mulVec,←(norm_commutes n i j hij a).eq,←mulVec_mulVec,hv a,mulVec_zero]

#print axioms cross_norm_identity
#print axioms actual_norm_identity
#print axioms actual_norm_nonneg
#print axioms norm_gauss
end
end LQG.Geometry.WedgeFlux
