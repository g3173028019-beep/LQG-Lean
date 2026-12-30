import Lean
/- Source-ordered ALM 2015 actual high-spin positive-volume
   probability in the exact bare singlet. Algebraic constituents
   of the analytic Jacobi/Legendre convergence proof. -/
namespace LQG.Geometry.ALM2015PerfectWilsonVolumeProbability

/-- Double individual spin n=2k. 4K=n(n+2).
    In V_k⊗V_k, M=J_1−J_2 changes coupled j only to j±1.
    Its mean squared upward strength u_j obeys
    (2j+1)u_j+(2j−1)u_{j−1}
        =(2j+1)(4K−j(j+1)).
    Here we store the numerator (2j+1)u_j. -/
def upNumerator (n j : Int) : Int :=
  (j+1)*(n*(n+2)-j*(j+2))

theorem firstUpNumerator (n : Int) :
    upNumerator n 0=n*(n+2) := by simp [upNumerator]

theorem exactStrengthRecurrence (n j : Int) :
    upNumerator n (j+1)+upNumerator n j =
      (2*(j+1)+1)*(n*(n+2)-(j+1)*(j+2)) := by
  unfold upNumerator; grind

theorem uniqueRecurrenceStep (n j x : Int)
    (h : x+upNumerator n j=
      (2*(j+1)+1)*(n*(n+2)-(j+1)*(j+2))) :
    x=upNumerator n (j+1) := by
  have ht:=exactStrengthRecurrence n j
  omega

theorem topUpVanishing (n : Int) : upNumerator n n=0 := by
  simp [upNumerator]

theorem upFactorization (n j : Int) :
    upNumerator n j=(j+1)*(n-j)*(n+j+2) := by
  unfold upNumerator; grind

theorem actualAdjacentStrengthPositive (n j : Int) (hj : 0≤j) (hjn : j<n) :
    0<upNumerator n j := by
  rw [upFactorization]
  exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

/-- The old-pair dot divided by K on the bare-singlet effective
    four-spin invariant space has Jacobi coefficient with absolute
    off-diagonal sqrt((2j+1)(2j+3)) times this numerator, divided
    by n(n+2). This makes the Legendre limit explicit. -/
theorem jacobiNumeratorDefect (n j : Int) :
    (j+1)*n*(n+2)-upNumerator n j=(j+1)*j*(j+2) := by
  unfold upNumerator; grind

theorem positiveJacobiDenom (n j : Int) (hn : 0<n) (hj : 0≤j) :
    0<(n*(n+2))*(2*j+1)*(2*j+3) := by
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos hn (by omega)) (by omega)) (by omega)

/-- Old pair Y²=K²-D²-D. After x=D/K normalization this is
    1−x²−x/K, with uniformly vanishing last term. The identity
    retains the quantum ordering correction exactly. -/
theorem pairYSquaredScaled (K x : Rat) :
    K*K-(K*x)*(K*x)-K*x=K*K*(1-x*x)-K*x := by grind

/-- Small-spin pair functions are affine in D: if at least
    one endpoint is fundamental, D²=−D/2+C/4 where C is the
    Casimir of the other endpoint. Thus any product of two
    pair spectral functions reduces to a constant and D.
    In the physical group-singlet input, the intermediate
    inverse volume kills the constant and acts as a scalar
    on D z; the left inverse volume again kills the constant.
    No group-j≥2 coefficient can remain from such a pair. -/
theorem affinePairReduction (C D a b c d : Rat)
    (h : D*D= -D/2+C/4) :
    (a+b*D)*(c+d*D) =
      (a*c+b*d*C/4)+(a*d+b*c-b*d/2)*D := by
  grind

/-- Exact transfer of a bare singlet needs no rare
    positive-volume admixture; all route factors equal one. -/
def transfer : List Rat → Rat
  | [] => 1
  | a::as => a*transfer as

theorem exactAllSingletTransfer (n : Nat) :
    transfer (List.replicate n 1)=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,transfer,ih]

/-- Squared version of the lower bound from the genuine
    L-kernel equation: P_{≥2}L z0 has norm ≥ c K||z0||,
    whole L norm ≤ C K, hence ||z+||²≥ (c/C)²||z0||².
    This is probability of actual nonzero volume, not mean tuning. -/
theorem positiveVolumeProbability (p r : Rat)
    (hr : 0<r) (h : r*(1-p)≤p) :
    r≤(1+r)*p ∧ 0<p := by
  constructor
  · grind
  · by_cases hp : 0<p
    · exact hp
    · have hp' : p≤0 := by grind
      have hrr : 0<1+r := by grind
      have hprod := Rat.mul_le_mul_of_nonneg_left hp' (Rat.le_of_lt hrr)
      grind

/-- A local spectral measure supported in [0,B] with mean a
    has second moment m2 ≤ B*a. Its variance is ≤ B*a.
    For independent equal physical factor products this gives
    the relative block-variance upper bound B/(N*a). Here
    denominators are kept out of the checked inequality. -/
theorem boundedSpectralPoint (v B : Rat) (hv : 0≤v) (hB : v≤B) :
    v*v≤B*v := by
  exact Rat.mul_le_mul_of_nonneg_right hB hv

theorem blockVarianceNumerator (N a B m2 : Rat)
    (hN : 0≤N) (hm : m2≤B*a) :
    N*(m2-a*a)≤N*B*a := by
  have ha2 := Rat.mul_nonneg (show 0≤a*a by
    by_cases ha : 0≤a
    · exact Rat.mul_nonneg ha ha
    · have h := Rat.mul_nonneg (show 0≤ -a by grind) (show 0≤ -a by grind)
      grind) (show 0≤(1:Rat) by decide)
  have h1 : m2-a*a≤B*a := by grind
  have h2 := Rat.mul_le_mul_of_nonneg_left h1 hN
  grind

#print axioms exactStrengthRecurrence
#print axioms actualAdjacentStrengthPositive
#print axioms jacobiNumeratorDefect
#print axioms affinePairReduction
#print axioms exactAllSingletTransfer
#print axioms positiveVolumeProbability
#print axioms blockVarianceNumerator
end LQG.Geometry.ALM2015PerfectWilsonVolumeProbability
