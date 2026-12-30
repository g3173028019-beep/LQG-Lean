import LQG.Continuum.ClockSpectralCutoff
/-! A three-port, pressure-independent obstruction for the compensated
Han clocks. Positivity of *all* Hankel matrices is insufficient: those
only see arbitrary positive measures and do not know that true
transfer levels have unit multiplicity per eigenstate. -/
namespace LQG.Continuum.ClockTraceShape
open Std Lean.Grind SpectralTail
variable {R:Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
def edge:List R→R | []=>0 | x::xs=>if x≤edge xs then edge xs else x
private theorem ppos {x:R}(h:0≤x)(n:Nat):0≤x^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h
private theorem mono_pow {x y:R}(p:0≤x)(le:x≤y)(n:Nat):x^n≤y^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero,Semiring.pow_zero];grind
 | succ n h=>
   have a:=OrderedRing.mul_le_mul_of_nonneg_right h p
   have b:=OrderedRing.mul_le_mul_of_nonneg_left le (ppos (show 0≤y by grind) n)
   rw [Semiring.pow_succ,Semiring.pow_succ];grind
private theorem posSum (L:List R)(P:∀x∈L,0≤x)(n:Nat):0≤totalPower n L:=by
 induction L with
 | nil=>simp [totalPower]
 | cons u l ih=>
  have p:=ppos (P u (by simp)) n;have b:=ih (fun x h=>P x (by simp [h]))
  simp only [totalPower];grind
private theorem member (L:List R)(P:∀x∈L,0≤x)(n:Nat)(x:R)(hx:x∈L):
 x^n≤totalPower n L:=by
 induction L with
 | nil=>simp at hx
 | cons y l ih=>
  obtain rfl|h:=List.mem_cons.mp hx
  · have p:=posSum l (fun x h=>P x (by simp [h])) n;simp only [totalPower];grind
  · have k:=ih (fun w h=>P w (by simp [h])) h;have py:=ppos (P y (by simp)) n
    simp only [totalPower];grind
private theorem extremes (L:List R):
 0≤edge L ∧ (∀x∈L,x≤edge L) ∧ (edge L=0 ∨ edge L∈L):=by
 induction L with
 | nil=>simp [edge]
 | cons y l ih=>by_cases h:y≤edge l <;> simp [edge,h] <;> grind
private theorem bounded (L:List R)(a:R)(P:∀x∈L,0≤x)(A:∀x∈L,x≤a)(n:Nat):
 totalPower (n+1) L≤totalPower 1 L*a^n:=by
 induction L with
 | nil=>simp only [totalPower];grind
 | cons x l ih=>
  have h:=ih (fun w h=>P w (by simp [h])) (fun w h=>A w (by simp [h]))
  have px:=P x (by simp)
  have z:=OrderedRing.mul_le_mul_of_nonneg_right (mono_pow px (A x (by simp)) n) px
  simp only [totalPower,Semiring.pow_one];rw [Semiring.pow_succ x];grind
private theorem nest (x:R)(n m:Nat):(x^n)^m=x^(n*m):=by
 induction m with
 | zero=>simp only [Nat.mul_zero,Semiring.pow_zero]
 | succ m ih=>rw [Semiring.pow_succ,ih,Nat.mul_succ,Semiring.pow_add]
/-- True for every unweighted finite transfer spectrum and every
choice of pressure. If one Z(q) falls below one and Z(1) stays
bounded, all longer clocks must have an exponential upper envelope.
It is preserved when a regulator and its pressure both move. -/
theorem cross_clock (L:List R)(P:∀x∈L,0≤x)(p q:Nat):
 (totalPower (p+1) L)^(q+1)≤(totalPower 1 L)^(q+1)*(totalPower (q+1) L)^p:=by
 let e:=edge L
 obtain ⟨ep,top,attained⟩:=extremes L
 have a:=bounded L e P top p
 have eh:e^(q+1)≤totalPower (q+1) L:=by
   rcases attained with z|h
   · dsimp only [e];rw [z,Semiring.pow_succ];have pp:=posSum L P (q+1);grind
   · exact member L P _ _ h
 have k:=mono_pow (posSum L P (p+1)) a (q+1)
 rw [CommSemiring.mul_pow] at k
 have z:(e^p)^(q+1)=(e^(q+1))^p:=by rw [nest,nest,Nat.mul_comm]
 rw [z] at k
 have b:=OrderedRing.mul_le_mul_of_nonneg_left (mono_pow (ppos ep _) eh p) (ppos (posSum L P 1) (q+1))
 grind
/-- Explicit impossible profile: M(k)=2/(k+1) are moments of the
positive continuous density 2 dx on [0,1]. At k=1,3,8 they already
violate the discrete-state inequality (1024 > 729). -/
theorem impossible_witness:
 ¬((2/9:Rat)^3≤(1:Rat)^3*(1/2:Rat)^7):=by decide +kernel
#print axioms cross_clock
#print axioms impossible_witness
end LQG.Continuum.ClockTraceShape
