import LQG.Kinematics.RepairALFourRayGauss

/-! Native arbitrary-spin pair grasp and original signed three-flux
commutator. This is the physical normalization needed in the prior
unequal magnetic Schwinger/Heron chart, not a fitted recoupling
matrix or a spin-1/2 calibration extrapolation. -/
noncomputable section
namespace LQG.Kinematics.ALFourRay
open Matrix Finset
open LQG.Geometry.PauliGrasp LQG.Geometry.ALGauss
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
variable {E:Type} [Fintype E] [LinearOrder E]

def pairDot (J:Legs (Fin 4) (SpinBasis (fun _:E=>0))) (i j:Fin 4) :
    Matrix (SpinBasis (fun _:E=>0)) (SpinBasis (fun _:E=>0)) ℂ :=
  J i .x*J j .x+J i .y*J j .y+J i .z*J j .z

/-- Actual pair scalar from total-ray fluxes. -/
def totalPairDot (n:E→ℕ) (r:E→Fin 4) (i j:Fin 4) : M n :=
  let J := rayLegs n r
  J i .x*J j .x+J i .y*J j .y+J i .z*J j .z

/-- For distinct total rays the pair-of-pairs commutator is precisely
i times the signed grasp using the same original angular momentum. -/
theorem actual_pair_commutator (n:E→ℕ) (r:E→Fin 4) (i j k:Fin 4)
    (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    br (totalPairDot n r i j) (totalPairDot n r i k)=
      Complex.I • grasp (rayLegs n r) (i,j,k) := by
  let J := rayLegs n r
  have hm (a b:Axis) :
      br (J i a*J j a) (J i b*J k b)=br (J i a) (J i b)*J j a*J k b := by
    unfold br
    calc
      _ = J i a*J i b*J j a*J k b-J i b*J i a*J j a*J k b := by
        have h1: J j a*J i b=J i b*J j a := rayLegs_commute n r j i hij.symm _ _
        have h2: J k b*J i a=J i a*J k b := rayLegs_commute n r k i hik.symm _ _
        have h3: J k b*J j a=J j a*J k b := rayLegs_commute n r k j hjk.symm _ _
        rw [Matrix.mul_assoc (J i a) (J j a),← Matrix.mul_assoc (J j a),h1,
          Matrix.mul_assoc (J i b) (J k b),← Matrix.mul_assoc (J k b),h2]
        simp only [← Matrix.mul_assoc]
        rw [Matrix.mul_assoc _ (J k b) (J j a),h3,← Matrix.mul_assoc]
      _ = _ := by noncomm_ring
  have hbr (a b:Axis) :
      br (J i a) (J i b)=rot a b (J i) := rayLegs_lie n r i a b
  change br (J i .x*J j .x+J i .y*J j .y+J i .z*J j .z)
    (J i .x*J k .x+J i .y*J k .y+J i .z*J k .z)=_
  calc
    _ = br (J i .x*J j .x) (J i .x*J k .x)+br (J i .x*J j .x) (J i .y*J k .y)+
        br (J i .x*J j .x) (J i .z*J k .z)+br (J i .y*J j .y) (J i .x*J k .x)+
        br (J i .y*J j .y) (J i .y*J k .y)+br (J i .y*J j .y) (J i .z*J k .z)+
        br (J i .z*J j .z) (J i .x*J k .x)+br (J i .z*J j .z) (J i .y*J k .y)+
        br (J i .z*J j .z) (J i .z*J k .z) := by unfold br; noncomm_ring
    _ = _ := by
      simp only [hm,hbr,rot,grasp,Matrix.smul_mul,Matrix.zero_mul,Matrix.neg_mul,
        zero_add,add_zero,smul_add,smul_sub]
      abel

/-- In the constituent determinant convention the pair contraction
has M_ij=n_i n_j/2 I−2 J_i·J_j. The scalar piece cancels from its
commutator. Here n_i are actual doubled total-spin labels on the
given recoupled block. -/
def pairContraction (n:E→ℕ) (r:E→Fin 4) (m:Fin 4→ℕ) (i j:Fin 4) : M n :=
  ((m i:ℂ)*(m j:ℂ)/2) • 1 - (2:ℂ) • totalPairDot n r i j

theorem pairContraction_signed_cubic (n:E→ℕ) (r:E→Fin 4) (m:Fin 4→ℕ)
    (i j k:Fin 4) (hij:i≠j) (hik:i≠k) (hjk:j≠k) :
    (-Complex.I) • br (pairContraction n r m i j) (pairContraction n r m i k)=
      (4:ℂ) • grasp (rayLegs n r) (i,j,k) := by
  let A := totalPairDot n r i j
  let B := totalPairDot n r i k
  let a := (m i:ℂ)*(m j:ℂ)/2
  let b := (m i:ℂ)*(m k:ℂ)/2
  have h : br (a • (1:M n)-(2:ℂ) • A) (b • (1:M n)-(2:ℂ) • B)=
      (4:ℂ) • br A B := by
    unfold br
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,smul_smul,smul_sub]
    rw [mul_comm b a]
    module
  change (-Complex.I) • br (a • (1:M n)-(2:ℂ) • A) (b • (1:M n)-(2:ℂ) • B)=_
  rw [h]
  change (-Complex.I) • (4:ℂ) • br (totalPairDot n r i j) (totalPairDot n r i k)=_
  rw [actual_pair_commutator n r i j k hij hik hjk,smul_smul,smul_smul]
  have hi : (-Complex.I)*(4:ℂ)*Complex.I=4 := by
    calc
      _ = -(4:ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; norm_num
  rw [hi]

#print axioms actual_pair_commutator
#print axioms pairContraction_signed_cubic
end LQG.Kinematics.ALFourRay
