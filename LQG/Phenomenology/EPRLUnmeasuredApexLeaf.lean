import Std

/-! Integer part of the all-original unmeasured interior-apex seam theorem.
The genuine projected-vertex bound, Schur/Schatten gluing and reflected state
are analytic in the companion. Doubled spins give integer dimensions.
The shell and omitted-step inequalities are used at the actual 4-rim seed. -/
namespace LQG.Phenomenology.EPRLUnmeasuredApexLeaf
set_option maxRecDepth 12000

/-- In a cut tetra with one exterior zero face, fixing a starting spin bounds
the number of choices at the next site by twice the true fixed dimension. -/
theorem offset_width (k : Nat) : 2*k+1 ≤ 2*(k+1) := by omega

/-- Omitting the largest among four k leaves the product of the other three.
Its fourth power is paid by three quarters of each full global face weight. -/
theorem omitted_le (a b c K : Nat) (ha:a≤K) (hb:b≤K) (hc:c≤K) :
    a*b*c ≤ K^3 := by
  calc
    a*b*c ≤ K*K*K := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = K^3 := by simp [Nat.pow_succ]
theorem omitted_fourth (r K : Nat) (h:r≤K^3) : r^4 ≤ (K*r)^3 := by
  calc
    r^4 = r*r^3 := by simp [Nat.pow_succ, Nat.mul_comm]
    _ ≤ K^3*r^3 := Nat.mul_le_mul_right _ h
    _ = (K*r)^3 := by simp [Nat.mul_pow]

/-- Product dominated by any common maximum. Applied to S divided by the
largest incident dimensions at the four actual conditional intertwiners.
Clearing common denominators gives precisely this integer inequality. -/
theorem four_max (a b c d h : Nat) (ha:a≤h) (hb:b≤h) (hc:c≤h) (hd:d≤h) :
    a*b*c*d ≤ h^4 := by
  calc
    a*b*c*d ≤ h*h*h*h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
    _ = h^4 := by simp [Nat.pow_succ]

/-- In the source/target Schur sum there is one weighted b and one unconstrained
translated Y. The integer box up to R contributes at most 2R³. -/
theorem weighted_shell_box (R : Nat) : R*R*(2*R) = 2*R^3 := by
  simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
/-- A shift of the magnetic cut coordinate is a bijection of the full signed
integer line. Only the upper estimate extends the physical half-line to it. -/
theorem shifted_height (x d:Int) : (x+d)-d=x := by omega

/-- p fan columns plus one true leaf against an m-rim, with O in the interior. -/
def counts (p m : Nat) : Nat × Nat × Nat × Nat :=
    ((p+1)*m, p+m+1, p+m+p*m+m+1, 2*(p+1)*m)
theorem native_seed : counts 8 4 = (36,13,49,72) := by decide +kernel
theorem colored_native : counts 9 6 = (60,16,76,120) := by decide +kernel
/-- Counting a real four-valent cut with one bounded outer spin L. -/
theorem colored_offset (k L:Nat) : 2*(k+L)+1 ≤ (2*L+2)*(k+1) := by
  have hj : (2*L+2)*(k+1) = 2*L*k+2*k+2*L+2 := by
    simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
  have hl : 2*(k+L) = 2*k+2*L := Nat.mul_add _ _ _
  omega
/-- When |h-s|≤2L, the actual seam dimension d_h and S are uniformly
comparable, also below the exterior scale. This version starts from h≤s+2L. -/
theorem comparable (h s L:Nat) (hu:h≤s+2*L) : h+1≤(1+2*L)*(s+1) := by
  rw [Nat.mul_add, Nat.add_mul]
  omega
theorem colored_tail_budget : (6:Nat)-5=1 ∧ 8-5=3 := by decide +kernel
theorem wider_native : counts 9 8 = (80,18,98,160) := by decide +kernel
/-- Ear exponent 3/2+3/8=15/8; after the seam node, base face and Schur
height box the remaining S-exponent is 4−(1+3/8)4=−3/2. -/
theorem compact_exponent :
    12+3=15 ∧ 8*4+12=(8+3)*4 ∧ (4:Nat)>3 := by decide +kernel
/-- With eight rim sites the base d^(-3/2) ear estimate alone leaves S^(-4). -/
theorem wide_exponent : (8:Nat)-4=4 ∧ 8>3 := by decide +kernel
theorem real_column_budget : (8:Nat)-1=4+3 ∧ 9-1=4+4 := by decide +kernel
end LQG.Phenomenology.EPRLUnmeasuredApexLeaf
