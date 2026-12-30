import LQG.Geometry.GeneralCoherentEnvelope
namespace LQG.Geometry.GeneralCoherentFrameLower
noncomputable section
open Matrix Finset
open LQG.Geometry.GeneralCoherentEnvelope
open LQG.Kinematics.Graph
open LQG.Geometry.GeneralCoherentHaar (kernel)
open LQG.Geometry.CoherentSaddleEnvelope (loss)

theorem pair_projection_bound (w a b:Vec) (ha:sqLength a=1) (hb:sqLength b=1) : (w ⬝ᵥa)^2+(w ⬝ᵥb)^2≤(1+|a ⬝ᵥb|)*sqLength w := by
  let A:=w ⬝ᵥa
  let B:=w ⬝ᵥb
  let d:=a ⬝ᵥb
  let S:=A^2+B^2
  let X:Vec:=A •a+B •b
  have hS:0≤S := by unfold S;positivity
  have hWX:w ⬝ᵥX=S := by
    unfold X S A B
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,pow_two] <;> ring
  have hX:sqLength X=S+2*d*A*B := by
    unfold X sqLength
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [show a ⬝ᵥa=1 from ha,show b ⬝ᵥb=1 from hb,show b ⬝ᵥa=a ⬝ᵥb from dotProduct_comm _ _]
    unfold S d
    ring
  have hm:2*d*A*B ≤ |d| * S := by
    by_cases hd:0≤d
    · rw [abs_of_nonneg hd];unfold S
      nlinarith only [mul_nonneg hd (sq_nonneg (A-B))]
    · rw [abs_of_neg (lt_of_not_ge hd)];unfold S
      nlinarith only [mul_nonneg (neg_nonneg.mpr (le_of_not_ge hd)) (sq_nonneg (A+B))]
  have hXle:sqLength X≤(1+|d|)*S := by rw [hX];nlinarith only [hm]
  have hc:=dot_cauchy w X
  rw [hWX] at hc
  have hp:=mul_le_mul_of_nonneg_left hXle (sqLength_nonneg w)
  change S≤(1+|d|)*sqLength w
  by_cases h0:S=0
  · rw [h0]; exact mul_nonneg (by positivity) (sqLength_nonneg w)
  · have hpos:0<S:=lt_of_le_of_ne hS (Ne.symm h0)
    have hineq : S * S ≤ ((1 + |d|) * sqLength w) * S := by
      calc
        S * S = S^2 := by ring
        _ ≤ sqLength w*sqLength X := hc
        _ ≤ sqLength w*((1+|d|)*S) := hp
        _ = _ := by ring
    exact le_of_mul_le_mul_right hineq hpos

variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem frame_from_pair (u:ι→SU2) (i j:ι) (hij:i≠j) : FrameLower u (1-|normal u i ⬝ᵥnormal u j|) := by
  intro w
  let loss(k:ι):ℝ:=sqLength w-(w ⬝ᵥnormal u k)^2
  have hl(k:ι):0≤loss k := by
    have h:=dot_cauchy w (normal u k)
    rw [normal_unit,mul_one] at h
    exact sub_nonneg.mpr h
  have hp:=pair_projection_bound w (normal u i) (normal u j) (normal_unit u i) (normal_unit u j)
  have hpair:(1-|normal u i ⬝ᵥnormal u j|)*sqLength w≤loss i+loss j := by unfold loss;nlinarith only [hp]
  have hsum:(∑k∈({i,j}:Finset ι),loss k)≤∑k,loss k := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _=>hl k)
  rw [Finset.sum_pair hij] at hsum
  exact hpair.trans hsum

theorem nonparallel_upper (u:ι→SU2) (i j:ι) (hij:i≠j) (hd:|normal u i ⬝ᵥnormal u j|<1) (n:ℕ) (g:SU2) : ‖kernel (equalSpins n) u g‖≤Real.exp (-((1-|normal u i ⬝ᵥnormal u j|)/2)*(n:ℝ)*loss g) := kernel_envelope u _ (frame_from_pair u i j hij) n g

#print axioms pair_projection_bound
#print axioms frame_from_pair
#print axioms nonparallel_upper
end
end LQG.Geometry.GeneralCoherentFrameLower
