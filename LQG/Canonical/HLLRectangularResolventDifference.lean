import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Module

/-! Literal rectangular resolvent estimate in the original HLL
gapless volume commutator proof (two different magnetic Hilbert
spaces). No same-space commutator or volume spectral gap. -/
namespace LQG.Canonical.HLLRectangularResolventDifference
open ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Rectangular resolvent identity, including both exact shift
inverses on their actual Hilbert blocks. -/
theorem resolvent_identity (A : K→L[ℂ] K) (B : H→L[ℂ] H) (X : H→L[ℂ] K)
    (z : ℂ) (RA : K→L[ℂ] K) (RB : H→L[ℂ] H)
    (ha : RA.comp (A-z • (1:K→L[ℂ] K))=1)
    (hb : (B-z • (1:H→L[ℂ] H)).comp RB=1) :
    RA.comp X - X.comp RB = -((RA.comp (A.comp X-X.comp B)).comp RB) := by
  have hA (u : K) : RA (A u-z•u)=u := by
    have h := congrArg (fun f : K→L[ℂ] K => f u) ha
    exact h
  have hB (u : H) : B (RB u)-z•RB u=u := by
    have h := congrArg (fun f : H→L[ℂ] H => f u) hb
    exact h
  ext u
  change RA (X u)-X (RB u) = -(RA (A (X (RB u))-X (B (RB u))))
  have g₁ := hA (X (RB u))
  have g₂ := congrArg (fun w : H => RA (X w)) (hB u)
  simp only [map_sub,map_smul] at g₁ g₂
  rw [map_sub]
  rw [sub_eq_iff_eq_add] at g₁ g₂
  rw [g₁,g₂]
  abel

theorem resolvent_norm (A : K→L[ℂ] K) (B : H→L[ℂ] H) (X : H→L[ℂ] K)
    (z : ℂ) (RA : K→L[ℂ] K) (RB : H→L[ℂ] H)
    (ha : RA.comp (A-z • (1:K→L[ℂ] K))=1)
    (hb : (B-z • (1:H→L[ℂ] H)).comp RB=1)
    (t : ℝ) (ht : 0<t) (hRA : ‖RA‖≤t⁻¹) (hRB : ‖RB‖≤t⁻¹) :
    ‖RA.comp X-X.comp RB‖ ≤ ‖A.comp X-X.comp B‖/t^2 := by
  rw [resolvent_identity A B X z RA RB ha hb,norm_neg]
  calc
    _ ≤ ‖RA.comp (A.comp X-X.comp B)‖*‖RB‖ := opNorm_comp_le _ _
    _ ≤ (‖RA‖*‖A.comp X-X.comp B‖)*‖RB‖ :=
      mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (t⁻¹*‖A.comp X-X.comp B‖)*t⁻¹ := by
      gcongr
    _ = _ := by field_simp <;> ring

/-- The actual plus/minus shifted resolvents of one positive or
negative Hermitian block (norm bound is the standard spectral
resolvent estimate). -/
structure ShiftPair (A : H→L[ℂ] H) (t : ℝ) where
  plus : H→L[ℂ] H
  minus : H→L[ℂ] H
  plus_right : plus.comp (A-(Complex.I*(t:ℂ)) • (1:H→L[ℂ] H))=1
  plus_left : (A-(Complex.I*(t:ℂ)) • (1:H→L[ℂ] H)).comp plus=1
  minus_right : minus.comp (A-(-Complex.I*(t:ℂ)) • (1:H→L[ℂ] H))=1
  minus_left : (A-(-Complex.I*(t:ℂ)) • (1:H→L[ℂ] H)).comp minus=1
  plus_norm : ‖plus‖≤t⁻¹
  minus_norm : ‖minus‖≤t⁻¹

def F (A : H→L[ℂ] H) (t : ℝ) (R : ShiftPair A t) : H→L[ℂ] H :=
  1-((t:ℂ)/(2*Complex.I)) • (R.plus-R.minus)

theorem F_difference (A : K→L[ℂ] K) (B : H→L[ℂ] H) (X : H→L[ℂ] K)
    (t : ℝ) (RA : ShiftPair A t) (RB : ShiftPair B t) :
    (F A t RA).comp X-X.comp (F B t RB) =
      -((t:ℂ)/(2*Complex.I)) •
        ((RA.plus.comp X-X.comp RB.plus)-(RA.minus.comp X-X.comp RB.minus)) := by
  ext u
  simp [F,sub_apply,smul_apply,map_sub,map_smul,smul_sub]
  module

/-- The two-sided min estimate of the actual resolvent integrand,
uniform in the block dimensions and including exact zero eigenvalues. -/
theorem F_norm_min (A : K→L[ℂ] K) (B : H→L[ℂ] H) (X : H→L[ℂ] K)
    (t : ℝ) (ht : 0<t) (RA : ShiftPair A t) (RB : ShiftPair B t)
    (hA : ‖F A t RA‖≤1) (hB : ‖F B t RB‖≤1) :
    ‖(F A t RA).comp X-X.comp (F B t RB)‖ ≤
      min (2*‖X‖) (‖A.comp X-X.comp B‖/t) := by
  apply le_min
  · calc
      _ ≤ ‖(F A t RA).comp X‖+‖X.comp (F B t RB)‖ := norm_sub_le _ _
      _ ≤ ‖F A t RA‖*‖X‖+‖X‖*‖F B t RB‖ := add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
      _ ≤ 1*‖X‖+‖X‖*1 := by gcongr
      _ = _ := by ring
  · rw [F_difference,norm_smul,norm_neg]
    have hn : ‖(t:ℂ)/(2*Complex.I)‖=t/2 := by
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Complex.norm_I]
      norm_num
    rw [hn]
    have hp := resolvent_norm A B X (Complex.I*(t:ℂ)) RA.plus RB.plus RA.plus_right RB.plus_left
      t ht RA.plus_norm RB.plus_norm
    have hm := resolvent_norm A B X (-Complex.I*(t:ℂ)) RA.minus RB.minus RA.minus_right RB.minus_left
      t ht RA.minus_norm RB.minus_norm
    calc
      _ ≤ (t/2)*(‖RA.plus.comp X-X.comp RB.plus‖ + ‖RA.minus.comp X-X.comp RB.minus‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (t/2)*(‖A.comp X-X.comp B‖/t^2+‖A.comp X-X.comp B‖/t^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hp hm) (by positivity)
      _ = _ := by field_simp <;> ring

#print axioms resolvent_identity
#print axioms F_norm_min
end
end LQG.Canonical.HLLRectangularResolventDifference
