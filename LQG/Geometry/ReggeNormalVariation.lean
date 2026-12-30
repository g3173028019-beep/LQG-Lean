import LQG.Geometry.FourDimensionalActualCurvature
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Real non-null normal-plane wedge variation of paper 28.
Use the actual metric inverse, fixed outward conormals, normalized
dual dot product, and the real continued rotation/boost branches. -/
namespace LQG.Geometry.ReggeNormalVariation
open Matrix
noncomputable section

abbrev V2 := Fin 2→ℝ
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ

def pairing (A : M2) (u v : V2) : ℝ :=
  u 0*(A 0 0*v 0+A 0 1*v 1)+u 1*(A 1 0*v 0+A 1 1*v 1)

def normalizedCross (A : M2) (u v : V2) : ℝ :=
  pairing A u v /(Real.sqrt |pairing A u u| * Real.sqrt |pairing A v v|)

/-- Actual derivative of the inverse of the two-dimensional normal-plane
metric: follows by differentiating the inverse identity, not a postulate
on the inverse jet. -/
theorem inverse_derivative (g gi : ℝ→M2) (S D : M2)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (S i j) 0)
    (hgi : ∀ i j, HasDerivAt (fun t => gi t i j) (D i j) 0)
    (hm : ∀ t, g t*gi t=1)
    (hmi : gi 0*g 0=1) :
    D=-(gi 0*S*gi 0) := by
  have h (i j : Fin 2) : HasDerivAt (fun t => (g t*gi t) i j)
      ((S*gi 0+g 0*D) i j) 0 := by
    have hh := ((hg i 0).mul (hgi 0 j)).add ((hg i 1).mul (hgi 1 j))
    convert hh using 1
    · funext t; simp [Matrix.mul_apply,Fin.sum_univ_two]
    · simp [Matrix.mul_apply,Fin.sum_univ_two]; ring
  have hz : S*gi 0+g 0*D=0 := by
    ext i j
    have hh := (h i j).deriv
    have hf : (fun t => (g t*gi t) i j) = fun _ => (1:M2) i j := by
      funext t; rw [hm]
    rw [hf,deriv_const] at hh
    exact hh.symm
  have hgD : g 0*D=-(S*gi 0) := by
    rw [← add_eq_zero_iff_eq_neg,add_comm]; exact hz
  calc
    D = gi 0*(g 0*D) := by rw [← Matrix.mul_assoc,hmi,one_mul]
    _ = _ := by rw [hgD,Matrix.mul_neg,Matrix.mul_assoc]

theorem pairing_derivative (gi : ℝ→M2) (D : M2) (u v : V2)
    (hd : ∀ i j, HasDerivAt (fun t => gi t i j) (D i j) 0) :
    HasDerivAt (fun t => pairing (gi t) u v) (pairing D u v) 0 := by
  unfold pairing
  exact ((((hd 0 0).mul_const _).add ((hd 0 1).mul_const _)).const_mul _).add
    ((((hd 1 0).mul_const _).add ((hd 1 1).mul_const _)).const_mul _)

theorem pairing_inverse_variation (N S : M2) (u v : V2)
    (hN : N.transpose=N) :
    pairing (-(N*S*N)) u v = -pairing S (N *ᵥ u) (N *ᵥ v) := by
  have hsym : N 1 0=N 0 1 := congrArg (fun M : M2 => M 0 1) hN
  simp [pairing, Matrix.mul_apply,Matrix.mulVec, dotProduct,Fin.sum_univ_two]
  rw [hsym]
  ring

theorem normalizedLength_derivative (a : ℝ→ℝ) (d ε : ℝ)
    (ha : HasDerivAt a d 0) (hε : ε=1 ∨ ε=-1) (ha0 : a 0=ε) :
    HasDerivAt (fun t => Real.sqrt |a t|) (ε*d/2) 0 := by
  rcases hε with h|h
  · rw [h] at ha0 ⊢
    have hpos : 0<a 0 := by linarith
    have hab : HasDerivAt (fun t => |a t|) (1*d) 0 := (hasDerivAt_abs_pos hpos).comp 0 ha
    have hn : |a 0|≠0 := by simp [ha0]
    have hs := hab.sqrt hn
    rw [ha0,abs_one,Real.sqrt_one,mul_one] at hs
    convert hs using 1 <;> ring
  · rw [h] at ha0 ⊢
    have hneg : a 0<0 := by linarith
    have hab : HasDerivAt (fun t => |a t|) (-1*d) 0 := (hasDerivAt_abs_neg hneg).comp 0 ha
    have hn : |a 0|≠0 := by simp [ha0]
    have hs := hab.sqrt hn
    rw [ha0,abs_neg,abs_one,Real.sqrt_one,mul_one] at hs
    convert hs using 1 <;> ring

/-- Both conormals are once scaled at the reference to unit absolute
norm. This computes the actual normalized dual-cross derivative,
including both varying normalization factors. -/
theorem actual_cross_derivative (g gi : ℝ→M2) (S D : M2) (u v : V2)
    (εu εv : ℝ)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (S i j) 0)
    (hgi : ∀ i j, HasDerivAt (fun t => gi t i j) (D i j) 0)
    (hm : ∀ t,g t*gi t=1) (hmi : gi 0*g 0=1) (hN : (gi 0).transpose=gi 0)
    (hεu : εu=1 ∨ εu=-1) (hεv : εv=1 ∨ εv=-1)
    (hu : pairing (gi 0) u u=εu) (hv : pairing (gi 0) v v=εv) :
    HasDerivAt (fun t => normalizedCross (gi t) u v)
      (-pairing S (gi 0 *ᵥ u) (gi 0 *ᵥ v)+
        (pairing (gi 0) u v)/2*(εu*pairing S (gi 0 *ᵥ u) (gi 0 *ᵥ u)+
          εv*pairing S (gi 0 *ᵥ v) (gi 0 *ᵥ v))) 0 := by
  have hd := inverse_derivative g gi S D hg hgi hm hmi
  have hcross := pairing_derivative gi D u v hgi
  have hU := normalizedLength_derivative (fun t => pairing (gi t) u u)
    (pairing D u u) εu (pairing_derivative gi D u u hgi) hεu hu
  have hV := normalizedLength_derivative (fun t => pairing (gi t) v v)
    (pairing D v v) εv (pairing_derivative gi D v v hgi) hεv hv
  have hU0 : Real.sqrt |pairing (gi 0) u u|=1 := by
    rw [hu]; rcases hεu with h|h <;> simp [h]
  have hV0 : Real.sqrt |pairing (gi 0) v v|=1 := by
    rw [hv]; rcases hεv with h|h <;> simp [h]
  have h := hcross.div (hU.mul hV) (show Real.sqrt |pairing (gi 0) u u| * 
    Real.sqrt |pairing (gi 0) v v|≠0 by rw [hU0,hV0,one_mul]; exact one_ne_zero)
  unfold normalizedCross
  convert h using 1
  simp only [Pi.mul_apply,hU0,hV0,one_mul,mul_one,one_pow,div_one]
  rw [hd,pairing_inverse_variation _ _ _ _ hN,pairing_inverse_variation _ _ _ _ hN,
    pairing_inverse_variation _ _ _ _ hN]
  ring

/-- Real positive-normal rotation derivative. -/
theorem positive_rotation (c : ℝ→ℝ) (dc : ℝ) (hc : HasDerivAt c dc 0)
    (hn : -1<c 0) (hp : c 0<1) :
    HasDerivAt (fun t => Real.arccos (c t)) (-dc/Real.sqrt (1-(c 0)^2)) 0 := by
  have h := (Real.hasDerivAt_arccos (ne_of_gt hn) (ne_of_lt hp)).comp 0 hc
  convert h using 1 <;> first | rfl | ring

/-- Mixed Lorentzian normal plane, actual real sectional angle in the
paper convention (outward conormals fix the sign of the dot product). -/
theorem mixed_lorentz_rotation (c : ℝ→ℝ) (dc : ℝ) (hc : HasDerivAt c dc 0) :
    HasDerivAt (fun t => Real.arsinh (c t)) (dc/Real.sqrt (1+(c 0)^2)) 0 := by
  have h := (Real.hasDerivAt_arsinh (c 0)).comp 0 hc
  convert h using 1 <;> first | rfl | ring

theorem same_lorentz_rotation_pos (c : ℝ→ℝ) (dc : ℝ) (hc : HasDerivAt c dc 0)
    (hm : 1<c 0) :
    HasDerivAt (fun t => Real.arcosh (c t)) (dc/Real.sqrt ((c 0)^2-1)) 0 := by
  have h := (Real.hasDerivAt_arcosh (show c 0∈Set.Ioi 1 from hm)).comp 0 hc
  convert h using 1 <;> first | rfl | ring

theorem same_lorentz_rotation_neg (c : ℝ→ℝ) (dc : ℝ) (hc : HasDerivAt c dc 0)
    (hm : c 0 < -1) :
    HasDerivAt (fun t => -Real.arcosh (-c t)) (dc/Real.sqrt ((c 0)^2-1)) 0 := by
  have h := ((Real.hasDerivAt_arcosh (show -(c 0)∈Set.Ioi 1 from (by linarith : 1 < -(c 0)))).comp 0 hc.neg).neg
  convert h using 1 <;> first | rfl | ring


/-- Orthogonal normalized projection of the second true unit normal
onto the first normal's face conormal direction. D is the nonzero
absolute normal-plane sine/boost denominator. -/
def conormal (n v : V2) (eps C D : ℝ) : V2 :=
  fun i => (v i-eps*C*n i)/D

theorem conormal_pair_variation (S : M2) (n v : V2) (eps C D : ℝ) :
    pairing S n (conormal n v eps C D) =
      (pairing S n v-eps*C*pairing S n n)/D := by
  simp [pairing,conormal]; ring

theorem pairing_sym (G : M2) (n v : V2) (h : G.transpose=G) :
    pairing G n v=pairing G v n := by
  have h01 : G 1 0=G 0 1 := congrArg (fun M : M2 => M 0 1) h
  simp only [pairing,h01]; ring

theorem actual_projected_conormal_norm (G : M2) (n v : V2) (eps eps' C D : ℝ)
    (hG : G.transpose=G) (hn : pairing G n n=eps)
    (hv : pairing G v v=eps') (hC : pairing G n v=C)
    (he : eps=1 ∨ eps=-1) (hD : 0<D) :
    pairing G (conormal n v eps C D) (conormal n v eps C D) =
      (eps'-eps*C^2)/D^2 := by
  have hsym := pairing_sym G v n hG
  have h := calc
    pairing G (conormal n v eps C D) (conormal n v eps C D) =
      (pairing G v v-eps*C*(pairing G n v+pairing G v n)+
        (eps*C)^2*pairing G n n)/(D^2) := by simp [pairing,conormal]; ring
    _ = (eps'-eps*C^2)/D^2 := by
      rw [hsym,hC,hn,hv]
      rcases he with h|h <;> rw [h] <;> ring
  exact h

/-- Exact two-conormal joint term of paper 28. In a positive normal
plane all causal signs contribute +1; in a Lorentzian normal plane
each face sign times its orthogonal conormal sign is -1. -/
theorem signed_joint_pair (S : M2) (n v : V2) (eps eps' C D η : ℝ)
    (hS : S.transpose=S) :
    η*(pairing S n (conormal n v eps C D)+
      pairing S v (conormal v n eps' C D))/2 =
    -η*((-pairing S n v+C/2*(eps*pairing S n n+eps'*pairing S v v))/D) := by
  rw [conormal_pair_variation,conormal_pair_variation,pairing_sym S v n hS]
  ring

/-- The reference orientation in the positive normal plane: the actual
arccos angle derivative equals precisely the sum of the two outward
normal/conormal terms (with one half). -/
theorem positive_angle_joint (c : ℝ→ℝ) (S : M2) (n v : V2) (C : ℝ)
    (hS : S.transpose=S) (hC : c 0=C) (hn : -1<C) (hp : C<1)
    (hd : HasDerivAt c (-pairing S n v+C/2*(pairing S n n+pairing S v v)) 0) :
    HasDerivAt (fun t => Real.arccos (c t))
      ((pairing S n (conormal n v 1 C (Real.sqrt (1-C^2)))+
        pairing S v (conormal v n 1 C (Real.sqrt (1-C^2))))/2) 0 := by
  have h := positive_rotation c _ hd (by rwa [hC]) (by rwa [hC])
  rw [hC] at h
  convert h using 1
  have hh := signed_joint_pair S n v 1 1 C (Real.sqrt (1-C^2)) 1 hS
  rw [one_mul,one_mul,one_mul] at hh
  rw [hh]
  ring

/-- Timelike-spacelike wedge: the actual real continued sectional
angle is the arsinh of the normalized dual inner product. Both
normal/conormal causal products are -1. -/
theorem mixed_angle_joint (c : ℝ→ℝ) (S : M2) (n v : V2) (eps eps' C : ℝ)
    (hS : S.transpose=S) (hC : c 0=C)
    (hd : HasDerivAt c (-pairing S n v+C/2*(eps*pairing S n n+eps'*pairing S v v)) 0) :
    HasDerivAt (fun t => Real.arsinh (c t))
      (-(pairing S n (conormal n v eps C (Real.sqrt (1+C^2)))+
        pairing S v (conormal v n eps' C (Real.sqrt (1+C^2))))/2) 0 := by
  have h := mixed_lorentz_rotation c _ hd
  rw [hC] at h
  convert h using 1
  have hh := signed_joint_pair S n v eps eps' C (Real.sqrt (1+C^2)) (-1) hS
  simpa using hh

theorem sameAngle_joint_pos (c : ℝ→ℝ) (S : M2) (n v : V2) (eps C : ℝ)
    (hS : S.transpose=S) (hC : c 0=C) (hp : 1<C)
    (hd : HasDerivAt c (-pairing S n v+C/2*(eps*pairing S n n+eps*pairing S v v)) 0) :
    HasDerivAt (fun t => Real.arcosh (c t))
      (-(pairing S n (conormal n v eps C (Real.sqrt (C^2-1)))+
        pairing S v (conormal v n eps C (Real.sqrt (C^2-1))))/2) 0 := by
  have h := same_lorentz_rotation_pos c _ hd (by rwa [hC])
  rw [hC] at h
  convert h using 1
  simpa using signed_joint_pair S n v eps eps C (Real.sqrt (C^2-1)) (-1) hS

theorem sameAngle_joint_neg (c : ℝ→ℝ) (S : M2) (n v : V2) (eps C : ℝ)
    (hS : S.transpose=S) (hC : c 0=C) (hn : C < -1)
    (hd : HasDerivAt c (-pairing S n v+C/2*(eps*pairing S n n+eps*pairing S v v)) 0) :
    HasDerivAt (fun t => -Real.arcosh (-c t))
      (-(pairing S n (conormal n v eps C (Real.sqrt (C^2-1)))+
        pairing S v (conormal v n eps C (Real.sqrt (C^2-1))))/2) 0 := by
  have h := same_lorentz_rotation_neg c _ hd (by rwa [hC])
  rw [hC] at h
  convert h using 1
  simpa using signed_joint_pair S n v eps eps C (Real.sqrt (C^2-1)) (-1) hS

#print axioms actual_projected_conormal_norm
#print axioms signed_joint_pair
#print axioms positive_angle_joint
#print axioms mixed_angle_joint
#print axioms sameAngle_joint_pos
#print axioms sameAngle_joint_neg

#print axioms inverse_derivative
#print axioms pairing_inverse_variation
#print axioms actual_cross_derivative
#print axioms positive_rotation
#print axioms mixed_lorentz_rotation
#print axioms same_lorentz_rotation_pos
#print axioms same_lorentz_rotation_neg
end
end LQG.Geometry.ReggeNormalVariation
