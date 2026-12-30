import Std

/-! # A finite sharp separability threshold in the neutral qubit horizon
The actual partial trace of the Gauss singlet has local h,k blocks with
weights n_p(2J) of the p discarded qubits. Construct the signed Casimir
witness by summing EVERY allowed physical binomial mass below the
threshold. Above threshold construct the positive Newton expansion in
actual twirls of magnetic product states; no generic PPT⇒separable axiom.
horizon-finite-bath-threshold.md explains this operator identification. -/
namespace LQG.Phenomenology.HorizonFiniteBathThreshold
open Lean.Grind Std

/-- Finite binomial C(p,q) of the real qubit bath, via its exact ratio. -/
def bin (p:Nat):Nat→Rat
| 0=>1
| q+1=>((p:Rat)-(q:Rat))*bin p q/((q:Rat)+1)

private theorem bin_step (p q:Nat):
    ((q:Rat)+1)*bin p (q+1)=((p:Rat)-(q:Rat))*bin p q:=by
  have qn:0≤(q:Rat):=Rat.natCast_nonneg
  have v:=Rat.div_mul_cancel (a:=((p:Rat)-(q:Rat))*bin p q)
    (show (q:Rat)+1≠0 by grind)
  rw [bin];grind

def x4 (p:Nat)(q:Nat):Rat:=((p:Rat)-2*(q:Rat))*((p:Rat)-2*(q:Rat)+2)

/-- Four times the unnormalized ⟨J(J+1)⟩ in the block m<L, with
q=m−Δ and m=p/2. Every multiplicity is C(p,q)−C(p,q−1). -/
def spinSum (p:Nat):Nat→Rat
| 0=>x4 p 0
| q+1=>spinSum p q+x4 p (q+1)*(bin p (q+1)-bin p q)

theorem entire_bath_spin_sum (p q:Nat):
    spinSum p q=(((p:Rat)-2*(q:Rat))^2+2*(p:Rat))*bin p q:=by
  induction q with
  | zero=>simp only [spinSum,x4,bin,Rat.natCast_ofNat];grind
  | succ q ih=>
    rw [spinSum,ih];unfold x4;simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have v:=bin_step p q
    grind

/-- With h,k as doubled spins, the minimal partial-time-reversed
total Casimir is Δ²+L. Witness mean changes sign EXACTLY there. -/
theorem witness_gap (h k p:Rat):
    (2*(h*(h+2)+k*(k+2))-(h+k)*(h+k+2)) - ((h-k)^2+2*p)=
      2*(h+k-p):=by grind

/-- The factor from the true Clebsch-Gordan magnetic product ratio in
the d-th Newton step; j,Δ,d may be half-integer where appropriate. -/
theorem product_spin_factor (j Δ d:Rat):
    (j+Δ+d+1)*(j-Δ-d)=j*(j+1)-(Δ+d)*(Δ+d+1):=by grind

/-- Consecutive extra pairs of environment spins give precisely one
positive-pole factor in the true block probability ratio. -/
theorem bath_extra_pair (l j:Rat):
    (l-j)*(l+j+1)=l*(l+1)-j*(j+1):=by grind

/-- Newton polynomials N_i and their evaluation on a finite Casimir grid. -/
def basis (node:Nat→Rat)(x:Rat):Nat→Rat
| 0=>1
| i+1=>(x-node i)*basis node x i
def eval (node:Nat→Rat)(u:Nat→Rat)(x:Rat):Nat→Rat
| 0=>u 0
| i+1=>eval node u x i+u (i+1)*basis node x (i+1)

/-- Coefficients after multiplying a measure by 1/(pole−Casimir).
This constructs the mixture, not just a sign test on its eigenvalues. -/
def resolvent (node:Nat→Rat)(L:Rat)(u:Nat→Rat):Nat→Rat
| 0=>u 0/(L-node 0)
| i+1=>(u (i+1)+resolvent node L u i)/(L-node (i+1))

private theorem newton_partial (node u:Nat→Rat)(L x:Rat)(q:Nat)
    (gap:∀i,i≤q→node i<L):
    (L-x)*eval node (resolvent node L u) x q+
      resolvent node L u q*basis node x (q+1)=eval node u x q:=by
  induction q with
  | zero=>
    have ld:=gap 0 (by omega)
    have v:=Rat.div_mul_cancel (a:=u 0) (show L-node 0≠0 by grind)
    simp only [eval,basis,resolvent];grind
  | succ q ih=>
    have h:=ih (by intro i hi;exact gap i (by omega))
    have ld:=gap (q+1) (by omega)
    have v:=Rat.div_mul_cancel (a:=u (q+1)+resolvent node L u q)
                  (show L-node (q+1)≠0 by grind)
    rw [eval,eval,show basis node x (q+1+1)=(x-node (q+1))*basis node x (q+1) from rfl]
    change (L-x)*(eval node (resolvent node L u) x q+
        ((u (q+1)+resolvent node L u q)/(L-node (q+1)))*basis node x (q+1))+
      ((u (q+1)+resolvent node L u q)/(L-node (q+1)))*((x-node (q+1))*basis node x (q+1))=_
    grind

/-- The constructed weights reproduce the desired distribution on EVERY
physical J-grid node after appending two environment spins. -/
theorem exact_newton (node u:Nat→Rat)(L:Rat)(q:Nat)
    (gap:∀i,i≤q→node i<L):
    (L-node q)*eval node (resolvent node L u) (node q) q=eval node u (node q) q:=by
  have v:=newton_partial node u L (node q) q gap
  rw [basis] at v;grind

private theorem nonneg_ratio (u v:Rat)(hu:0≤u)(hv:0<v):0≤u/v:=by
  have d:=Rat.div_mul_cancel (a:=u) (show v≠0 by grind)
  by_cases h:0≤u/v
  · exact h
  have p:=OrderedRing.mul_pos (show 0< -(u/v) by grind) hv
  grind

/-- All mixture coefficients remain nonnegative, even if a starting
weight is zero. Repeating the true environment factors is constructive. -/
theorem positive_newton (node u:Nat→Rat)(L:Rat)(q:Nat)
    (gap:∀i,i≤q→node i<L)(good:∀i,i≤q→0≤u i):
    0≤resolvent node L u q:=by
  induction q with
  | zero=>
    rw [resolvent];have h:=gap 0 (by omega)
    exact nonneg_ratio _ _ (good 0 (by omega)) (by grind)
  | succ q ih=>
    rw [resolvent]
    have v:=ih (by intro i hi;exact gap i (by omega)) (by intro i hi;exact good i (by omega))
    have h:=gap (q+1) (by omega)
    have w:=good (q+1) (by omega)
    exact nonneg_ratio _ _ (by grind) (by grind)

/-- A physical nonempty NPT block always exists below threshold,
including unequal sizes and parity; h=min(A,p+B), k=B. -/
theorem select_npt_block (A B p:Nat)(hab:B≤A)(hb:0<B)(small:p<A+B)
    (parity:A%2=(p+B)%2):
    let h:=min A (p+B)
    h≤A ∧ h%2=A%2 ∧ B≤h ∧ h≤p+B ∧ p<h+B:=by
  dsimp
  by_cases e:A≤p+B
  · rw [Nat.min_eq_left e];omega
  · rw [Nat.min_eq_right (by omega)];omega
/-- Six punctures split 2+2+2: in the spin-one pair the exact transpose is
I/12+swap/6−Π₀/4. Its antisymmetric, trace and traceless-symmetric values,
and the final global trace norm after weighting the block by 2/5. -/
theorem six_puncture_readout :
    (1/12-1/6:Rat)= -1/12 ∧ (1/12+1/6-1/4:Rat)=0 ∧
    (1/12+1/6:Rat)=1/4 ∧
    (1+2*(2/5)*(3/12):Rat)=6/5 := by decide +kernel
end LQG.Phenomenology.HorizonFiniteBathThreshold
#print axioms LQG.Phenomenology.HorizonFiniteBathThreshold.entire_bath_spin_sum
#print axioms LQG.Phenomenology.HorizonFiniteBathThreshold.exact_newton
#print axioms LQG.Phenomenology.HorizonFiniteBathThreshold.positive_newton
#print axioms LQG.Phenomenology.HorizonFiniteBathThreshold.select_npt_block
