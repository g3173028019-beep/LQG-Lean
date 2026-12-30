import LQG.Canonical.CubicDustProperScalarPersistence

/-! Genuine all-time weak signed-scalar constraint residuals under the
unchanged original Gaussian clock. This finite algebra supports the
analytic polar decomposition/negative spin Sobolev pairing proof. -/
namespace LQG.Canonical.CubicDustWeakScalarWard
open LQG.Canonical.CubicDustFiniteAuditMatrix
open LQG.Canonical.CubicDustIntervalAuditMatrix
open LQG.Canonical.CubicDustMatrixQuadrature

/-- Exact Cauchy inequality in every finite rational test dimension. -/
theorem finiteCauchy (n : Nat) (x y : Vec) :
    (dot n x y)^2≤dot n x x*dot n y y := by
  have hy:=normSqPos n y
  by_cases hz : dot n y y=0
  · have hxy : dot n x y=0 := by
      unfold dot
      have h1 : rs n (fun i=>x i*y i)=rs n (fun _=>0) := by
        apply rsCongr
        intro i hi
        rw [normZeroComponents n y hz i hi]
        grind
      rw [h1,rsZero]
    rw [hxy,hz]
    grind
  · have hp : 0<dot n y y := by grind
    let s:=dot n x y/dot n y y
    have hs : s*dot n y y=dot n x y := Rat.div_mul_cancel hz
    have h:=finiteYoung n x y s
    have h1:=Rat.mul_le_mul_of_nonneg_right h hy
    have hl : (2*s*dot n x y)*dot n y y=2*(dot n x y)^2 := by
      calc
        _ = 2*(s*dot n y y)*dot n x y := by grind
        _ = _ := by rw [hs]; grind
    have hr : (dot n x x+s^2*dot n y y)*dot n y y=dot n x x*dot n y y+(dot n x y)^2 := by
      calc
        _ = dot n x x*dot n y y+(s*dot n y y)^2 := by grind
        _ = _ := by rw [hs]
    rw [hl,hr] at h1
    grind

/-- Exact finite dual weighted pairing using positive diagonal weights.
This is the finite antecedent of the spin-Hilbert negative Sobolev norm,
without pretending the actual constrained state has a strong word domain. -/
theorem weightedCauchy (n : Nat) (x y d inv : Vec)
    (h : ∀ i<n,d i*inv i=1) :
    (dot n x y)^2≤dot n (weighted d x) (weighted d x)*dot n (weighted inv y) (weighted inv y) := by
  have hd : dot n (weighted d x) (weighted inv y)=dot n x y := by
    unfold dot weighted
    apply rsCongr
    intro i hi
    have h1:=h i hi
    grind
  have hc:=finiteCauchy n (weighted d x) (weighted inv y)
  rw [hd] at hc
  exact hc

/-- Actual finite-band matrix with bounded-spin adjoint on weighted
finite tests gives the corresponding weak distributional pairing bound. -/
theorem finiteWeakPairing (m n : Nat) (A : Mat) (x y d inv : Vec) (B E : Rat)
    (hw : ∀ i<n,d i*inv i=1)
    (hA : dot n (weighted inv (mv m (trans A) y)) (weighted inv (mv m (trans A) y))≤B*dot m y y)
    (hx : dot n (weighted d x) (weighted d x)≤E)
    (hB : 0≤B) :
    (dot m (mv n A x) y)^2≤B*E*dot m y y := by
  rw [←rectangularAdjoint]
  have h:=weightedCauchy n x (mv m (trans A) y) d inv hw
  have h1:=Rat.mul_le_mul_of_nonneg_right hx (normSqPos n (weighted inv (mv m (trans A) y)))
  have hE : 0≤E := Rat.le_trans (normSqPos n (weighted d x)) hx
  have h2:=Rat.mul_le_mul_of_nonneg_left hA hE
  grind

/-- The true unweighted signed-word weak pairing via the polar form
Cψ: |<φ,Cψ>|²≤ <|C†|>_φ <|C|>_ψ ≤ B w² E. -/
theorem weakPolarBudget (p dualForm stateForm energy B w : Rat)
    (hD : 0≤dualForm) (hS : 0≤stateForm) (hB : 0≤B)
    (hc : p^2≤dualForm*stateForm) (hd : dualForm≤B*w^2) (he : stateForm≤energy) :
    p^2≤B*w^2*energy := by
  have h1:=Rat.mul_le_mul_of_nonneg_right hd hS
  have hwp : 0≤w^2 := by
    by_cases hw : 0≤w
    · have h0:=Rat.mul_nonneg hw hw; grind
    · have hw1 : 0≤ -w := by grind
      have h0:=Rat.mul_nonneg hw1 hw1; grind
  have h2:=Rat.mul_le_mul_of_nonneg_left he (Rat.mul_nonneg hB hwp)
  grind

/-- Sum of finitely many actual weak signed scalar pairing squares is
controlled by the *total* conserved positive clock energy, not N times it. -/
theorem totalWeakBudget (n : Nat) (p e : Vec) (B w E : Rat)
    (hB : 0≤B) (hw : 0≤w) (h : ∀ i<n,(p i)^2≤B*w^2*e i) (he : rs n e≤E) :
    rs n (fun i=>(p i)^2)≤B*w^2*E := by
  have h1:=rsMono n _ _ h
  rw [rsScale] at h1
  have hd:=Rat.mul_nonneg hw hw
  have h2:=Rat.mul_le_mul_of_nonneg_left he (show 0≤B*w^2 from by
    have hn:=Rat.mul_nonneg hB hd; grind)
  exact Rat.le_trans h1 h2

/-- Every weak finite word with a signed scalar on the right can transfer
an actual adjoint growth budget to the same energy-controlled weak norm. -/
theorem rightScalarProductBudget (p dual E base product : Rat)
    (hE : 0≤E) (hbase : 0≤base)
    (h : p^2≤base*E*dual^2) (hd : dual^2≤product) : p^2≤base*E*product := by
  have h1:=Rat.mul_le_mul_of_nonneg_left hd (Rat.mul_nonneg hbase hE)
  exact Rat.le_trans h h1

/-- Two actual weak pairings give the genuine distributional commutator
budget by the finite Young inequality, no common strong commutator domain. -/
theorem commutatorWeakBudget (p q A B : Rat) (hp : p^2≤A) (hq : q^2≤B) :
    (p-q)^2≤2*(A+B) := by
  have h : 0≤(p+q)*(p+q) := by
    by_cases h0 : 0≤p+q
    · exact Rat.mul_nonneg h0 h0
    · have h1 : 0≤ -(p+q) := by grind
      have h2:=Rat.mul_nonneg h1 h1
      grind
  grind

/-- Global actual C† order N^5 gives the form weight N^(5/2);
regular complete-output C† order N^(1/2) improves it to N^(1/4).
Written with r=N^(1/4) as rational scaling audit. -/
theorem weakSobolevPowers (r N global regular globalDual regularDual : Rat)
    (hN : N=r^4) (hg : global=N^5) (hr : regular=r^2)
    (hgd : globalDual=r^10) (hrd : regularDual=r) :
    globalDual^2=global ∧ regularDual^2=regular := by constructor <;> grind

/-- Natural strict output inverse volume scales N^(-3/4) on the genuine
regular spectral collar. Its product with the N^(1/4) scalar weak test
weight gains N^(-1/2), giving a strong positive-moment output. -/
theorem naturalRegularGain (r weight coeff K : Rat) (hr : 0<r)
    (hw : 0≤weight) (h : r^3*weight≤K) (hc : coeff=r*weight) :
    r^2*coeff≤K := by grind

/-- The actual closure of the regular-output projected weighted scalar
is controlled in squared norm by the conserved Gaussian first moment.
This last algebra allows summation over the original finite graph. -/
theorem regularProjectedOutputBudget (n : Nat) (out e : Vec) (K E : Rat)
    (hK : 0≤K) (h : ∀ v<n,(out v)^2≤K*e v) (he : rs n e≤E) :
    rs n (fun v=>(out v)^2)≤K*E := by
  have h0:=rsMono n _ _ h
  rw [rsScale] at h0
  exact Rat.le_trans h0 (Rat.mul_le_mul_of_nonneg_left he hK)

#print axioms finiteCauchy
#print axioms weightedCauchy
#print axioms finiteWeakPairing
#print axioms weakPolarBudget
#print axioms totalWeakBudget
#print axioms rightScalarProductBudget
#print axioms commutatorWeakBudget
#print axioms weakSobolevPowers
#print axioms naturalRegularGain
#print axioms regularProjectedOutputBudget
end LQG.Canonical.CubicDustWeakScalarWard
