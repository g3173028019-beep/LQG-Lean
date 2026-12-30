import Init.Grind
/-! Algebraic sign of the full mean-free boundary response at the Regge fold.
The actual Gram coefficients, positive stiffness and interval normalization
are in continuum-regge-killing-forced-threshold.py and the analytic note. -/
namespace LQG.Continuum.ReggeCircleForcedFold
open Lean Grind

/-- At F_l=0, D=Kx and D_l=F_ll+K_l x, x=(2πk)^2.
No derivative of D may be set to zero by first going on shell. -/
theorem derivative_numerator (A Ap K Kp X D Dp Fpp : Rat)
    (h : D=K*X) (hh : Dp=Fpp+Kp*X) :
    2*Ap*D-A*Dp=(2*Ap*K-A*Kp)*X-A*Fpp := by grind

structure Mode where
  inverseK2 : Rat
  spectralWeight : Rat
  positiveK : 0<inverseK2
  nonnegWeight : 0≤spectralWeight

def damage (a b : Rat) (q : Mode) : Rat :=
 (a*q.inverseK2+b*q.inverseK2^2)*q.spectralWeight

private theorem factor_pos (a b : Rat) (ha : 0<a) (hb : 0<b) (q : Mode) :
  0<a*q.inverseK2+b*q.inverseK2^2 := by
  have h:=OrderedRing.mul_pos ha q.positiveK
  have j:=OrderedRing.mul_pos hb (OrderedRing.mul_pos q.positiveK q.positiveK)
  grind

theorem damage_nonneg (a b : Rat) (ha : 0<a) (hb : 0<b) (q : Mode) :
  0≤damage a b q := by
  have h:=factor_pos a b ha hb q
  exact OrderedRing.mul_nonneg (by grind) q.nonnegWeight

theorem damage_pos (a b : Rat) (ha : 0<a) (hb : 0<b) (q : Mode)
   (h : 0<q.spectralWeight) : 0<damage a b q :=
  OrderedRing.mul_pos (factor_pos a b ha hb q) h

def total (a b : Rat) : List Mode → Rat
| [] => 0
| s::ss => damage a b s+total a b ss

theorem finite_modes (a b : Rat) (ha : 0<a) (hb : 0<b)
    (m : List Mode) :
  0≤total a b m ∧ ((∃ s∈m, 0<s.spectralWeight) → 0<total a b m) := by
  induction m with
  | nil => simp [total]
  | cons s t ih =>
    have h:=damage_nonneg a b ha hb s
    constructor
    · change 0≤damage a b s+total a b t
      grind
    · intro ⟨q,hq,hv⟩
      change 0<damage a b s+total a b t
      rcases List.mem_cons.mp hq with hq|hq
      · subst q
        have hh:=damage_pos a b ha hb s hv
        grind
      · have ht:=ih.2 ⟨q,hq,hv⟩
        grind

#print axioms finite_modes
end LQG.Continuum.ReggeCircleForcedFold
