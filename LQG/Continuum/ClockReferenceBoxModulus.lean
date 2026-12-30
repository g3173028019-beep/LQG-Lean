import LQG.Continuum.ClockSpectralCutoff
import LQG.Continuum.ClockRoundingCore
/-! A cap on one ACTUAL positive-time trace bounds each transfer
level by one: no independent estimate of its spectral edge. This yields
a volume/rank-independent modulus in every transfer direction after
a common reference-box normalization. -/
namespace LQG.Continuum.ClockShapeModulus
open Std Lean.Grind SpectralTail
attribute [local instance] Semiring.natCast
variable {R:Type}[CommRing R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
private theorem ppow {x:R}(h:0≤x)(n:Nat):0≤x^n:=by
 induction n with
 | zero=>rw [Semiring.pow_zero];exact OrderedRing.zero_le_one
 | succ n ih=>rw [Semiring.pow_succ];exact OrderedRing.mul_nonneg ih h
private theorem masspos (n:Nat)(L:List R)(P:∀x∈L,0≤x):0≤totalPower n L:=by
 induction L with
 | nil=>simp [totalPower]
 | cons x l ih=>have u:=ih (fun y hy=>P y (by simp [hy]));have v:=ppow (P x (by simp)) n
                simp only [totalPower];grind
private theorem single (n:Nat)(L:List R)(P:∀x∈L,0≤x)(x:R)(hx:x∈L):x^n≤totalPower n L:=by
 induction L with
 | nil=>simp at hx
 | cons y l ih=>rcases List.mem_cons.mp hx with e|h
                · subst x;have u:=masspos n l (fun z hz=>P z (by simp [hz]));simp only [totalPower];grind
                · have u:=ih (fun z hz=>P z (by simp [hz])) h;have v:=ppow (P y (by simp)) n
                  simp only [totalPower];grind
private theorem up {x:R}(h:1≤x)(n:Nat):1≤x^n:=by
 have xp:0≤x:=by have := OrderedRing.zero_le_one (R:=R);grind
 induction n with
 | zero=>rw [Semiring.pow_zero];grind
 | succ n ih=>have A:=OrderedRing.mul_le_mul_of_nonneg_right ih xp;rw [Semiring.pow_succ];grind
theorem capped (L:List R)(P:∀x∈L,0≤x)(N:Nat)(cap:totalPower (N+1) L≤1):
 ∀x∈L,x≤1:=by
 intro x hx
 by_cases done:x≤1
 · exact done
 have hp:=P x hx
 have gt:1≤x:=by grind
 have lift:=OrderedRing.mul_le_mul_of_nonneg_right (up gt N) hp
 have bd:=single (N+1) L P x hx
 rw [Semiring.pow_succ] at bd;grind
private theorem grid (L:List R)(P:∀x∈L,0≤x)(U:∀x∈L,x≤1)(N p k:Nat):
 0≤totalPower (N+p) L-totalPower (N+(p+k)) L ∧
 ((p:R)+1)*(totalPower (N+p) L-totalPower (N+(p+k)) L)≤(k:R)*totalPower N L:=by
 induction L with
 | nil=>simp only [totalPower];constructor <;> grind
 | cons x l ih=>
   have prev:=ih (fun z hz=>P z (by simp [hz])) (fun z hz=>U z (by simp [hz]))
   have u:=PhysicalClock.scalar_grid (P x (by simp)) (U x (by simp)) p k
   have q:=ppow (P x (by simp)) N
   have h:=OrderedRing.mul_nonneg q u.1
   have b:=OrderedRing.mul_le_mul_of_nonneg_left u.2 q
   simp only [Semiring.pow_add] at h b
   simp only [totalPower,Semiring.pow_add];constructor <;> grind

/-- Once the anchor trace is ≤1, the loss in k steps, at distance p
from the anchor, is at most k/(p+1). No nonzero lower bound, transfer
rank, maximum eigenvalue input or normalization by a number of states. -/
theorem reference_modulus (L:List R)(P:∀x∈L,0≤x)(N p k:Nat)
 (cap:totalPower (N+1) L≤1):
 0≤totalPower (N+1+p) L-totalPower (N+1+(p+k)) L ∧
 ((p:R)+1)*(totalPower (N+1+p) L-totalPower (N+1+(p+k)) L)≤(k:R):=by
 have a:=grid L P (capped L P N cap) (N+1) p k
 have b:=OrderedRing.mul_le_mul_of_nonneg_left cap (OrderedRing.natCast_nonneg (R:=R) (a:=k))
 exact ⟨a.1,by grind⟩
#print axioms capped
#print axioms reference_modulus
end LQG.Continuum.ClockShapeModulus
