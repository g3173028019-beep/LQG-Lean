import LQG.SpinFoam.MelonPhaseProductJet

/-! Exact algebraic integration-by-parts identity for a Fourier mode.
D is a derivative along one genuine chart phase, e obeys De=lambda e,
and the integral scales by a fixed scalar tau when multiplying by
lambda. Boundary-zero is required for exactly the differentiated
compact integrands, not for arbitrary ring functions. This produces
the inverse-frequency power used by the phase-chart Abel analysis.
The actual Lebesgue/Haar integral and differentiability hypotheses
are not part of this abstract core kernel receipt. -/
namespace LQG.SpinFoam.DampedDerivative
open Lean.Grind Std

variable {R K : Type} [CommRing R] [CommRing K]

structure ModeIntegral (R K : Type) [CommRing R] [CommRing K] where
  I : R→K
  lambda : R
  tau : K
  add : ∀x y,I (x+y)=I x+I y
  scale : ∀x,I (lambda*x)=tau*I x

theorem mode_integration_step (D : DiffLaw R) (I : ModeIntegral R K)
    (f e : R) (mode : D.D e=I.lambda*e)
    (boundary : I.I (D.D (f*e))=0) :
    I.I (D.D f*e)= -I.tau*I.I (f*e) := by
  rw [D.mul,mode,I.add] at boundary
  have E:f*(I.lambda*e)=I.lambda*(f*e) := by grind
  rw [E,I.scale] at boundary
  grind

theorem repeated_mode_ibp (D : DiffLaw R) (I : ModeIntegral R K)
    (f e : R) (mode : D.D e=I.lambda*e) (k : Nat)
    (boundary : ∀j<k,I.I (D.D ((iterates D f j)*e))=0) :
    I.I (iterates D f k*e)=(-I.tau)^k*I.I (f*e) := by
  induction k with
  | zero => simp only [iterates,Semiring.pow_zero,Semiring.one_mul]
  | succ k ih =>
    have A:=ih (fun j hj=>boundary j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have H:=mode_integration_step D I (iterates D f k) e mode (boundary k (Nat.lt_succ_self k))
    rw [←iterates_succ,H,A,Semiring.pow_succ]
    grind

variable {S : Type} [Field S] [LE S] [LT S] [LawfulOrderLT S] [IsLinearOrder S] [OrderedRing S]
attribute [local instance] Semiring.natCast

theorem NormAt.minus_one (M : NormAt K S) : M.mag (-1)=1 := by
  have E:(-1:K)^2=1 := by grind
  have H:=congrArg M.mag E
  rw [M.power,M.one] at H
  have P:=M.nonnegative (-1)
  have A:=OrderedRing.zero_lt_one (R:=S)
  have J:(M.mag (-1)-1)*(M.mag (-1)+1)=0 := by grind
  rcases Field.of_mul_eq_zero J with J|J <;> grind

theorem NormAt.neg (M : NormAt K S) (x : K) : M.mag (-x)=M.mag x := by
  have E:-x=(-1)*x := by grind
  rw [E,M.mul,M.minus_one,Semiring.one_mul]

theorem mode_magnitude_exact (D : DiffLaw R) (I : ModeIntegral R K) (M : NormAt K S)
    (f e : R) (mode : D.D e=I.lambda*e) (k : Nat)
    (boundary : ∀j<k,I.I (D.D ((iterates D f j)*e))=0) :
    M.mag (I.I (iterates D f k*e))=(M.mag I.tau)^k*M.mag (I.I (f*e)) := by
  rw [repeated_mode_ibp D I f e mode k boundary,M.mul,M.power,M.neg]

theorem pow_positive (x : S) (h : 0<x) (k : Nat) : 0<x^k := by
  induction k with
  | zero => rw [Semiring.pow_zero];exact OrderedRing.zero_lt_one
  | succ k ih => rw [Semiring.pow_succ];exact OrderedRing.mul_pos ih h

theorem mode_inverse_frequency_bound (D : DiffLaw R) (I : ModeIntegral R K) (M : NormAt K S)
    (f e : R) (mode : D.D e=I.lambda*e) (k : Nat)
    (boundary : ∀j<k,I.I (D.D ((iterates D f j)*e))=0)
    (τpos : 0<M.mag I.tau) (C : S)
    (bound : M.mag (I.I (iterates D f k*e))≤C) :
    M.mag (I.I (f*e))≤C/(M.mag I.tau)^k := by
  rw [mode_magnitude_exact D I M f e mode k boundary] at bound
  have P:=pow_positive (M.mag I.tau) τpos k
  rw [Field.div_eq_mul_inv]
  apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ P).mpr
  simpa only [CommSemiring.mul_comm] using bound

/-- If the highest-frequency mode n≥1 is used for integration
by parts, replace n^-k by 2^k (n+1)^-k. The separate n=0 amplitude
bound then yields a single estimate valid for all spin tuples. -/
theorem shifted_frequency_bound (n k : Nat) (hn : 0<n)
    (V C : S) (hV:0≤V) (hC:0≤C)
    (h:V≤C/(n:S)^k) :
    V≤(2:S)^k*C/((n+1:Nat):S)^k := by
  have N : 0<(n:S) := by
    -- use positive natural numeral successor decomposition
    obtain ⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [hm,Semiring.natCast_succ]
    have m0:0≤(m:S) := by
      simpa only [Semiring.natCast_zero] using (OrderedRing.natCast_le_natCast_of_le (R:=S) 0 m (Nat.zero_le m))
    have O:=OrderedRing.zero_lt_one (R:=S)
    grind
  have L : (1:S)≤(n:S) := by
    simpa only [Semiring.natCast_one] using (OrderedRing.natCast_le_natCast_of_le (R:=S) 1 n (by omega))
  have P0 : (0:S)≤((n+1:Nat):S) := by
    rw [Semiring.natCast_succ]
    grind
  have P : ((n+1:Nat):S)≤2*(n:S) := by
    rw [Semiring.natCast_succ]
    grind
  have Q:=power_monotone ((n+1:Nat):S) (2*(n:S)) P0 P k
  rw [CommSemiring.mul_pow] at Q
  have Nk:=pow_positive (n:S) N k
  have O:0<((n+1:Nat):S) := by rw [Semiring.natCast_succ];have E:=OrderedRing.zero_lt_one (R:=S);grind
  have N1k:=pow_positive ((n+1:Nat):S) O k
  rw [Field.div_eq_mul_inv] at h ⊢
  apply (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ N1k).mpr
  have A:=OrderedRing.mul_le_mul_of_nonneg_left Q hV
  have B:V*(n:S)^k≤C := (Field.IsOrdered.le_mul_inv_iff_mul_le _ _ Nk).mp h
  have C' := OrderedRing.mul_le_mul_of_nonneg_left B (pow_nonnegative (2:S) (by have E:=OrderedRing.zero_lt_one (R:=S);grind) k)
  grind

#print axioms mode_integration_step
#print axioms repeated_mode_ibp
#print axioms mode_inverse_frequency_bound
#print axioms shifted_frequency_bound
end LQG.SpinFoam.DampedDerivative
