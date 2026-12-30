import LQG.Phenomenology.RotatingHorizonResolvedEntropy
import Mathlib.Data.Int.ModEq

/-! # Actual root-of-unity angular Casimir on the integrable alcove
At θ=π/(k+2) take [x]=sin(xθ)/sin θ. For spin a/2 the standard
quadratic central character [a/2][a/2+1] separates all integrable spins.
FPPR (arXiv:1212.5166, §IV, eq. 32) impose a q-Casimir and a magnetic
constraint as well as the physical area window. We check these joint label
tests, *not* a quantization of their additional boundary fields. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open LQG.Phenomenology.Horizon Real Finset
noncomputable section

def qnumber(k:ℕ)(x:ℝ):ℝ:=sin (x*phase k 1)/sin (phase k 1)
def angularCasimir(k a:ℕ):ℝ:=qnumber k ((a:ℝ)/2)*qnumber k ((a:ℝ)/2+1)

theorem casimir_central_character(k a:ℕ):
    angularCasimir k a=(cos (phase k 1)-cos (phase k (a+1)))/(2*sin (phase k 1)^2):=by
  let θ:=phase k 1
  let x:=(a:ℝ)/2*θ;let y:=((a:ℝ)/2+1)*θ
  have add:x+y=phase k (a+1):=by unfold x y θ phase;push_cast;ring
  have sub:y-x=θ:=by unfold x y;ring
  have trig:cos θ-cos (phase k (a+1))=2*sin x*sin y:=by rw [←sub,←add,cos_sub,cos_add];ring
  change sin x/sin θ*(sin y/sin θ)=(cos θ-cos (phase k (a+1)))/(2*sin θ^2)
  rw [trig];ring

theorem casimir_lt {k a b:ℕ}(hab:a<b)(hb:b≤k):
    angularCasimir k a<angularCasimir k b:=by
  rw [casimir_central_character,casimir_central_character]
  have s:0<sin (phase k 1):=mode_sine_pos (d:=0) (Nat.zero_le k)
  apply div_lt_div_of_pos_right _ (by positivity)
  apply sub_lt_sub_left
  have A:=mode_angles (hab.le.trans hb);have B:=mode_angles hb
  apply cos_lt_cos_of_nonneg_of_le_pi (A.1.le.trans A.2.1) (by linarith only [B.1,B.2.2])
  unfold phase;apply div_lt_div_of_pos_right _ (by positivity);apply mul_lt_mul_of_pos_right _ pi_pos;exact_mod_cast (Nat.succ_lt_succ hab)

theorem casimir_eq_iff {k a c:ℕ}(ha:a≤k)(hc:c≤k):
    angularCasimir k a=angularCasimir k c ↔ a=c:=by
  constructor
  · intro eq;rcases lt_trichotomy a c with h|h|h
    · exact False.elim ((casimir_lt h hc).ne eq)
    · exact h
    · exact False.elim ((casimir_lt h ha).ne' eq)
  · rintro rfl;rfl

/-- r is the lowering index in spin a/2. Magnetic projection is in doubled
integer units, so the modulus is 2k, not k. -/
def accepted (k c a r:ℕ):Prop:=
  angularCasimir k a=angularCasimir k c ∧ Int.ModEq (2*(k:ℤ)) ((a:ℤ)-2*r) (c:ℤ)

theorem unwrapped_constraints {k c a r:ℕ}(ha:a≤k)(hc:c<k)(hr:r≤a):
    accepted k c a r ↔ a=c ∧ r=0:=by
  constructor
  · rintro ⟨eq,h⟩;obtain rfl: a=c:=(casimir_eq_iff ha hc.le).mp eq
    rw [Int.modEq_iff_dvd] at h
    have hd:2*(k:ℤ)∣2*(r:ℤ):=by convert h using 1;ring
    have hz:=Int.eq_zero_of_dvd_of_nonneg_of_lt (show (0:ℤ)≤2*(r:ℤ) by omega) (show 2*(r:ℤ)<2*(k:ℤ) by omega) hd
    exact ⟨rfl,by omega⟩
  · rintro ⟨rfl,rfl⟩;exact ⟨rfl,by simp⟩

/-- Number of conventional magnetic basis states surviving both constraints in
one copy of an integrable representation. No postulated degeneracy. -/
def angularMultiplicity(k c a:ℕ):ℕ:=by
  classical exact ((range (a+1)).filter (accepted k c a)).card

theorem projected_multiplicity {k c a:ℕ}(ha:a≤k)(hc:c<k):
    angularMultiplicity k c a=if a=c then 1 else 0:=by
  classical
  unfold angularMultiplicity
  have e:(range (a+1)).filter (accepted k c a)=(if a=c then {0} else ∅):=by
    ext r;rw [mem_filter];by_cases H:a=c
    · rw [if_pos H,mem_singleton];constructor
      · rintro ⟨h,h'⟩;exact ((unwrapped_constraints ha hc (by have:=mem_range.mp h;omega)).mp h').2
      · rintro rfl;exact ⟨by simp,(unwrapped_constraints ha hc (Nat.zero_le a)).mpr ⟨H,rfl⟩⟩
    · rw [if_neg H];simp only [notMem_empty,iff_false];rintro ⟨h,h'⟩
      exact H ((unwrapped_constraints ha hc (by have:=mem_range.mp h;omega)).mp h').1
  rw [e];split_ifs <;> simp

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.projected_multiplicity
