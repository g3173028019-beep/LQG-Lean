import LQG.Geometry.ActualAL
import Mathlib.Algebra.BigOperators.Fin

/-! Actual four total-ray magnetic Gauss reduction. Every microscopic
outgoing endpoint belongs to one of four direction groups. Sum the genuine
group-derived flux matrices on each ray, retain the exact Lie brackets
and common Gauss closure, and eliminate the fourth ray including the
noncommuting repeated-ray terms. This is the original signed cubic
calculation, not a classical commuting-vector substitution. -/
noncomputable section
namespace LQG.Kinematics.ALFourRay
open LQG.Geometry.PauliGrasp LQG.Geometry.ALGauss
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.FiniteLegGauss
open Matrix Finset
variable {E : Type} [Fintype E] [LinearOrder E]

abbrev M (n : E → ℕ) := Matrix (SpinBasis n) (SpinBasis n) ℂ
abbrev XStar (n : E → ℕ) := SpinBasis n → ℂ

def rayLegs (n : E → ℕ) (r : E → Fin 4) : Legs (Fin 4) (SpinBasis n) :=
  fun k a => ∑ e ∈ Finset.univ.filter (fun e => r e=k), geomLegs n e a

theorem rayLegs_commute (n : E → ℕ) (r : E → Fin 4) (i j : Fin 4)
    (hij : i≠j) (a b : Axis) :
    rayLegs n r i a*rayLegs n r j b = rayLegs n r j b*rayLegs n r i a := by
  simp only [rayLegs,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f hf
  apply Finset.sum_congr rfl
  intro e he
  have hn : e≠f := by
    intro h
    subst f
    exact hij ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)
  exact legs_commute n e f hn a b

theorem rayLegs_lie (n : E → ℕ) (r : E → Fin 4) (i : Fin 4) (a b : Axis) :
    br (rayLegs n r i a) (rayLegs n r i b) = rot a b (rayLegs n r i) := by
  let S := Finset.univ.filter (fun e => r e=i)
  have h (e : E) (he : e∈S) : ∑ f ∈ S, br (geomLegs n e a) (geomLegs n f b) =
      rot a b (geomLegs n e) := by
    rw [Finset.sum_eq_single e]
    · exact lift_su2 (dim n) (fun k => LQG.Geometry.SpinParity.localSpin (n k))
        (fun k => local_lie (n k)) e a b
    · intro f _ hf
      exact sub_eq_zero.mpr (legs_commute n e f hf.symm a b)
    · simp [he]
  calc
    _ = ∑ e ∈ S, ∑ f ∈ S, br (geomLegs n e a) (geomLegs n f b) := by
      change br (∑ e∈S,geomLegs n e a) (∑ e∈S,geomLegs n e b) = _
      unfold br
      rw [Finset.sum_mul_sum,Finset.sum_mul_sum,
        Finset.sum_comm (f := fun e f => geomLegs n e b * geomLegs n f a),
        ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib]
    _ = ∑ e∈S, rot a b (geomLegs n e) := Finset.sum_congr rfl h
    _ = _ := by
      cases a <;> cases b <;>
        simp [rot,rayLegs,S,← Finset.smul_sum,Finset.sum_neg_distrib]

theorem rayLegs_total (n : E → ℕ) (r : E → Fin 4) (a : Axis) :
    ∑ k, rayLegs n r k a = ∑ e, geomLegs n e a := by
  simp only [rayLegs,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp

theorem ray_gauss (n : E → ℕ) (r : E → Fin 4) (v : XStar n)
    (hv : gauss (geomLegs n) v) : gauss (rayLegs n r) v := by
  intro a
  rw [rayLegs_total]
  exact hv a

/-- Repeated-ray contributions are not separately zero. The two offending
terms cancel only via the exact quantum commutators. -/
theorem repeated_grasp_cancel (n : E → ℕ) (r : E → Fin 4) (i j : Fin 4)
    (hij : i≠j) :
    grasp (rayLegs n r) (i,j,i) + grasp (rayLegs n r) (i,j,j) = 0 := by
  let J := rayLegs n r
  have move (a b c : Axis) : J i a*J j b*J i c = J i a*J i c*J j b := by
    rw [Matrix.mul_assoc,rayLegs_commute n r j i hij.symm b c,← Matrix.mul_assoc]
  have hi (a b : Axis) : J i a*J i b-J i b*J i a = rot a b (J i) :=
    rayLegs_lie n r i a b
  have hj (a b : Axis) : J j a*J j b-J j b*J j a = rot a b (J j) :=
    rayLegs_lie n r j a b
  calc
    _ = ((J i .x*J i .z-J i .z*J i .x)*J j .y +
        (J i .y*J i .x-J i .x*J i .y)*J j .z +
        (J i .z*J i .y-J i .y*J i .z)*J j .x) +
      (J i .x*(J j .y*J j .z-J j .z*J j .y) +
       J i .y*(J j .z*J j .x-J j .x*J j .z) +
       J i .z*(J j .x*J j .y-J j .y*J j .x)) := by
      change grasp J (i,j,i)+grasp J (i,j,j)=_
      simp only [grasp,move]
      noncomm_ring
    _ = _ := by
      rw [hi .x .z,hi .y .x,hi .z .y,hj .y .z,hj .z .x,hj .x .y]
      simp only [rot,Matrix.neg_mul,Matrix.smul_mul,Matrix.mul_smul]
      abel

theorem swap_grasp_last (n : E → ℕ) (r : E → Fin 4) (i j k : Fin 4) (h : j≠k) :
    grasp (rayLegs n r) (i,k,j) = -grasp (rayLegs n r) (i,j,k) := by
  let J := rayLegs n r
  have move (a b c : Axis) : J i a*J k b*J j c = J i a*J j c*J k b := by
    rw [Matrix.mul_assoc,rayLegs_commute n r k j h.symm b c,← Matrix.mul_assoc]
  change grasp J (i,k,j) = -grasp J (i,j,k)
  simp only [grasp,move]
  noncomm_ring

theorem swap_grasp_first (n : E → ℕ) (r : E → Fin 4) (i j k : Fin 4) (h : i≠j) :
    grasp (rayLegs n r) (j,i,k) = -grasp (rayLegs n r) (i,j,k) := by
  let J := rayLegs n r
  have move (a b c : Axis) : J j a*J i b*J k c = J i b*J j a*J k c := by
    rw [rayLegs_commute n r j i h.symm a b]
  change grasp J (j,i,k) = -grasp J (i,j,k)
  simp only [grasp,move]
  noncomm_ring

/-- Applying Gauss closure on the RIGHT of the oriented cubic, before
eliminating any operator, is essential. -/
theorem grasp_gauss_sum (n : E → ℕ) (r : E → Fin 4) (i j : Fin 4)
    (v : XStar n) (hv : gauss (geomLegs n) v) :
    (∑ k : Fin 4, grasp (rayLegs n r) (i,j,k)) *ᵥ v = 0 := by
  let J := rayLegs n r
  have h := ray_gauss n r v hv
  have hz (a : Axis) : (∑ k, J k a)*ᵥv=0 := h a
  change (∑ k : Fin 4, grasp J (i,j,k))*ᵥv=0
  simp only [grasp,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Matrix.add_mulVec,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,
    add_zero,sub_zero]

private theorem four_sum {P : Type*} [AddCommMonoid P] (f : Fin 4 → P) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ,Fin.sum_univ_two]
  abel

theorem fourth_elimination (n : E → ℕ) (r : E → Fin 4) (v : XStar n)
    (hv : gauss (geomLegs n) v) :
    grasp (rayLegs n r) (0,1,3) *ᵥ v = -(grasp (rayLegs n r) (0,1,2) *ᵥ v) ∧
    grasp (rayLegs n r) (0,2,3) *ᵥ v = grasp (rayLegs n r) (0,1,2) *ᵥ v ∧
    grasp (rayLegs n r) (1,2,3) *ᵥ v = -(grasp (rayLegs n r) (0,1,2) *ᵥ v) := by
  let J := rayLegs n r
  let q (i j k : Fin 4) : XStar n := grasp J (i,j,k)*ᵥv
  have cancel (i j : Fin 4) (h : i≠j) : q i j i+q i j j=0 := by
    change grasp J (i,j,i)*ᵥv+grasp J (i,j,j)*ᵥv=0
    rw [← Matrix.add_mulVec,repeated_grasp_cancel n r i j h,Matrix.zero_mulVec]
  have sums (i j : Fin 4) : q i j 0+q i j 1+q i j 2+q i j 3=0 := by
    have h := grasp_gauss_sum n r i j v hv
    rw [Matrix.sum_mulVec] at h
    change ∑ k, q i j k = 0 at h
    rw [four_sum] at h
    exact h
  have swapL (i j k : Fin 4) (h : j≠k) : q i k j = -(q i j k) := by
    change grasp J (i,k,j)*ᵥv=-(grasp J (i,j,k)*ᵥv)
    rw [swap_grasp_last n r i j k h,Matrix.neg_mulVec]
  have swapF (i j k : Fin 4) (h : i≠j) : q j i k = -(q i j k) := by
    change grasp J (j,i,k)*ᵥv=-(grasp J (i,j,k)*ᵥv)
    rw [swap_grasp_first n r i j k h,Matrix.neg_mulVec]
  have h01 : q 0 1 2+q 0 1 3=0 := by
    have h := sums 0 1
    rw [cancel 0 1 (by decide),zero_add] at h
    exact h
  have h02 : -(q 0 1 2)+q 0 2 3=0 := by
    calc
      _ = (q 0 2 0+q 0 2 2)+(q 0 2 1+q 0 2 3) := by
        rw [cancel 0 2 (by decide),zero_add,swapL 0 1 2 (by decide)]
      _ = q 0 2 0+q 0 2 1+q 0 2 2+q 0 2 3 := by abel
      _ = 0 := sums _ _
  have h12 : q 0 1 2+q 1 2 3=0 := by
    calc
      _ = (q 1 2 1+q 1 2 2)+(q 1 2 0+q 1 2 3) := by
        rw [cancel 1 2 (by decide),zero_add,swapL 1 0 2 (by decide),swapF 0 1 2 (by decide),neg_neg]
      _ = q 1 2 0+q 1 2 1+q 1 2 2+q 1 2 3 := by abel
      _ = 0 := sums _ _
  change q 0 1 3=-(q 0 1 2) ∧ q 0 2 3=q 0 1 2 ∧ q 1 2 3=-(q 0 1 2)
  exact ⟨eq_neg_of_add_eq_zero_right h01,by simpa using eq_neg_of_add_eq_zero_right h02,
    eq_neg_of_add_eq_zero_right h12⟩

def groupedOrientation (n : E → ℕ) (r : E → Fin 4)
    (τ : Fin 4 → LQG.Geometry.FluxTetrahedron.V) : M n :=
  (orientation τ (0,1,2) : ℂ) • grasp (rayLegs n r) (0,1,2) +
  (orientation τ (0,1,3) : ℂ) • grasp (rayLegs n r) (0,1,3) +
  (orientation τ (0,2,3) : ℂ) • grasp (rayLegs n r) (0,2,3) +
  (orientation τ (1,2,3) : ℂ) • grasp (rayLegs n r) (1,2,3)

def sigma (τ : Fin 4 → LQG.Geometry.FluxTetrahedron.V) : ℝ :=
  orientation τ (0,1,2)-orientation τ (0,1,3)+orientation τ (0,2,3)-orientation τ (1,2,3)

theorem groupedOrientation_reduce (n : E → ℕ) (r : E → Fin 4)
    (τ : Fin 4 → LQG.Geometry.FluxTetrahedron.V) (v : XStar n)
    (hv : gauss (geomLegs n) v) :
    groupedOrientation n r τ *ᵥv =
      (sigma τ : ℂ) • (grasp (rayLegs n r) (0,1,2) *ᵥv) := by
  obtain ⟨h1,h2,h3⟩ := fourth_elimination n r v hv
  simp only [groupedOrientation,Matrix.add_mulVec,Matrix.smul_mulVec,h1,h2,h3,sigma,
    Complex.ofReal_sub,Complex.ofReal_add,sub_smul,add_smul,smul_neg]
  abel

#print axioms rayLegs_commute
#print axioms rayLegs_lie
#print axioms ray_gauss
#print axioms repeated_grasp_cancel
#print axioms fourth_elimination
#print axioms groupedOrientation_reduce
end LQG.Kinematics.ALFourRay
