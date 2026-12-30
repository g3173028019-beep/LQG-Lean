import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SelfDualClosedRealityClock

/-! Exact local obstruction for the Wilson-Ewing 2015 closed self-dual
constraint on its actual Eq.(54) reality norm. The infinite-dimensional
domain and current arguments are analytic in the accompanying note. -/

section Field
variable {R : Type} [Field R]

def thetaPair (hu hv b : R) (i j : Bool) : R :=
  match i,j with
  | false,false => hu
  | false,true => b
  | true,false => -b
  | true,true => hv

theorem original_forward (hu hv b:R) :
    thetaPair hu hv b false true = b := rfl

theorem original_backward (hu hv b:R) :
    thetaPair hu hv b true false = -b := rfl

/-- Difference of the actual weighted transpose entries. -/
theorem weighted_transpose_defect (w v hu hv b:R) :
    w*thetaPair hu hv b false true -
      v*thetaPair hu hv b true false = (w+v)*b := by
  simp only [thetaPair]
  grind

/-- Imaginary numerator of the expectation in the state (1,i).
The genuine normalized state gives one half of this expression. -/
theorem phase_pair_imaginary (b r s:R) :
    b*r-(-b*s)=b*(r+s) := by grind

/-- The real ±4 stencil has equal unnormalized entries. -/
theorem distant_weight_asymmetry (w v a:R) :
    w*(-a)-v*(-a)=a*(v-w) := by grind

/-- Parity-even normalized doubling preserves any positive-side
matrix element since the negative side carries the same entry. -/
theorem parity_doubling (c x:R) (hc:2*c*c=1) :
    c*c*x+c*c*x=x := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem reality_weight_strict_defect (w v b:R)
    (hw:0<w) (hv:0<v) (hb:0<b) :
    0<(w+v)*b := by
  have hp : 0<w+v := by grind
  exact OrderedRing.mul_pos hp hb

theorem no_positive_diagonal_reality_symmetry (w v hu hv b:R)
    (hw:0<w) (hvp:0<v) (hb:0<b) :
    w*thetaPair hu hv b false true ≠
      v*thetaPair hu hv b true false := by
  intro h
  have hd := weighted_transpose_defect w v hu hv b
  have hp := reality_weight_strict_defect w v b hw hvp hb
  grind

theorem normalized_phase_expectation_nonreal (b r s:R)
    (hb:0<b) (hr:0<r) (hs:0<s) :
    0 < b*r-(-b*s) := by
  have hp : 0<r+s := by grind
  have h := OrderedRing.mul_pos hb hp
  rw [phase_pair_imaginary]
  exact h

theorem distant_reality_defect (w v a:R) (hwv:w<v) (ha:0<a) :
    0 < w*(-a)-v*(-a) := by
  have hp : 0<v-w := by grind
  rw [distant_weight_asymmetry]
  exact OrderedRing.mul_pos ha hp

/-- For every positive ratio, the phase witness is bounded from below
by the unweighted curvature hopping scale. -/
theorem phase_witness_lower (r s b:R) (hr:0<r) (hs:0<s)
    (hb:0<b) (hrs:r*s=1) :
    b*(r+s) ≥ 2*b := by
  have hsqr : 0 ≤ (r-s)^2 := by
    by_cases h : 0 ≤ r-s
    · have hmul := OrderedRing.mul_nonneg h h
      grind
    · have hn : 0 ≤ s-r := by grind
      have hh := OrderedRing.mul_nonneg hn hn
      grind
  have hh : 0 ≤ (r+s-2)*(r+s+2) := by grind
  have hp : 0<r+s+2 := by grind
  have hsum : 2 ≤ r+s := by
    by_cases h : 2 ≤ r+s
    · exact h
    · exfalso
      have hn : r+s-2<0 := by grind
      have hn' : 0 < -(r+s-2) := by grind
      have hh' := OrderedRing.mul_pos hn' hp
      grind
  have hm : 0 ≤ (r+s-2)*b := by
    exact OrderedRing.mul_nonneg (by grind) (by grind)
  grind

end OrderedField

end LQG.Phenomenology.SelfDualClosedRealityClock
