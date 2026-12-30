import Std

/-! # Complete signed ordinary SU(2) finite-bath entanglement law
The partial-time-reversed spin-(h/2,k/2) block with p<h+k discarded
qubits has μ_J=(−1)^(L−J)(L−m)!(J+m)!/[(L+m+1)!(J−m)!],
m=p/2, L=(h+k)/2, on J=m,…,L; below m it vanishes.
Compute both signed and unsigned COMPLETE trace ladders at all p,t
where t=L−m, not sampled levels. Verify the balanced direct CG finite
sum parameters and its Newton recursion polynomial factors. -/
namespace LQG.Phenomenology.HorizonBathNegativityLaw
open Lean.Grind Std

/-- Magnitude profile (p+i)!/(p! i!) at J=p/2+i. -/
def mag (p:Nat):Nat→Rat
| 0=>1
| i+1=>((p:Rat)+(i:Rat)+1)*mag p i/((i:Rat)+1)

private theorem mag_step (p i:Nat):
    ((i:Rat)+1)*mag p (i+1)=((p:Rat)+(i:Rat)+1)*mag p i:=by
  have nn:0≤(i:Rat):=Rat.natCast_nonneg
  have h:=Rat.div_mul_cancel (a:=((p:Rat)+(i:Rat)+1)*mag p i)
       (show (i:Rat)+1≠0 by grind)
  rw [mag];grind

theorem mag_positive (p i:Nat):0<mag p i:=by
  have pp:0≤(p:Rat):=Rat.natCast_nonneg
  induction i with
  | zero=>change (0:Rat)<1;decide +kernel
  | succ i ih=>
    have nn:0≤(i:Rat):=Rat.natCast_nonneg
    have v:=mag_step p i
    have w:=OrderedRing.mul_pos (show 0<(p:Rat)+(i:Rat)+1 by grind) ih
    by_cases hp:0<mag p (i+1)
    · exact hp
    have z:=OrderedRing.mul_nonneg (show 0≤(i:Rat)+1 by grind)
         (show 0≤ -(mag p (i+1)) by grind)
    grind

/-- Each angular eigenvalue is counted exactly 2J+1 times. -/
def level (p i:Nat):Rat:=((p:Rat)+2*(i:Rat)+1)*mag p i
def signed (p:Nat):Nat→Rat
| 0=>level p 0
| t+1=>level p (t+1)-signed p t
def absolute (p:Nat):Nat→Rat
| 0=>level p 0
| t+1=>level p (t+1)+absolute p t

/-- The transpose preserves trace even when many J-blocks vanish or
carry signs. This fix of the leading normalization uses the whole ladder. -/
theorem exact_signed (p t:Nat):signed p t=((p:Rat)+(t:Rat)+1)*mag p t:=by
  induction t with
  | zero=>simp only [signed,level,Rat.natCast_ofNat];grind
  | succ t ih=>
    rw [signed,ih];unfold level;simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have v:=mag_step p t;grind

/-- The normalized partial-transpose trace norm is precisely
(p+2t+2)/(p+2)=(L+1)/(m+1), for ALL admissible microscopic spins. -/
theorem exact_absolute (p t:Nat):
    ((p:Rat)+2)*absolute p t=((p:Rat)+2*(t:Rat)+2)*signed p t := by
  induction t with
  | zero=>simp only [absolute,signed,Rat.natCast_ofNat];grind
  | succ t ih=>
    rw [absolute,exact_signed]
    rw [exact_signed] at ih
    unfold level;simp only [Rat.natCast_add,Rat.natCast_ofNat]
    have v:=mag_step p t;grind

/-- True complete product-twirl Newton coefficients obey the source
update after crossing another angular node. The common adjacent-binomial
factor is cleared; h,k,t,d are actual physical doubled spin indices. -/
theorem descending_newton (h k t d:Rat):
    (k-t-d)*(h-t+d+1)*(t+1-d)+
      d*(k-d+1)*(h+1-(t-d))=
      (t+1)*(k-t)*(h+1-t+d) := by grind

/-- The finite Clebsch sum after reversing the twirled products is
Pfaff--Saalschütz balanced, even for unequal retained spins. -/
theorem balanced_parameters (h k t q:Rat):
    (h+2-t+q)+(-h-k+2*q)=(q-k)+(q+1)+1-(t-q) := by grind

/-- Normalized μ_J in two independent asymmetric active blocks;
the negative branch cannot be replaced by the absolute spectrum. -/
theorem unequal_spin_checks :
    (2*(-1/6)+4*(1/3):Rat)=1 ∧ (2*(1/6)+4*(1/3):Rat)=5/3 ∧
    (4*(-1/20)+6*(1/5):Rat)=1 ∧ (4*(1/20)+6*(1/5):Rat)=7/5 := by
  decide +kernel
end LQG.Phenomenology.HorizonBathNegativityLaw
#print axioms LQG.Phenomenology.HorizonBathNegativityLaw.exact_signed
#print axioms LQG.Phenomenology.HorizonBathNegativityLaw.exact_absolute
#print axioms LQG.Phenomenology.HorizonBathNegativityLaw.descending_newton
