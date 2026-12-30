/-
Copyright (c) 2026 Jinzheng Li. All rights reserved.
Adapted from Physlib.Cosmology.FLRW.MatterContent, by Philippe Kevorkian
and Jinzheng Li, at 45c525ecdbbb813012746495ba62fa2ffa5249ee.
Released under the Apache License, Version 2.0; see UPSTREAM-Apache-2.0.txt.

Change in this project: the integrating-factor argument is transported
from typed FLRW time / scale factor to real proper time and positive
physical volume, so the statement also applies to homogeneous Bianchi I.
The pressure and mLQC-I barrier bridges below are project additions.
-/
import LQG.Phenomenology.DecemberBasinBarrier
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reuse of the classical barotropic conservation law without importing classical Friedmann
Upstream: `density_eq_of_continuityEquation_eos` / `density_scaling` in
`Physlib/Cosmology/FLRW/MatterContent.lean`, Apache-2.0. No classical
Einstein evolution is imposed on the loop-corrected background. Only the
separately conserved matter equation and a positive volume are needed.
-/
namespace LQG.Phenomenology.MatterTransfer

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.December2026
open scoped BigOperators
noncomputable section

theorem volume_density_scaling {w : ℝ} {V ρ : ℝ→ℝ} (hV : ∀ t,0<V t)
    (hd : Differentiable ℝ V)
    (hcons : ∀ t, HasDerivAt ρ (-(1+w)*(deriv V t/V t)*ρ t) t)
    (t t0 : ℝ) : ρ t = ρ t0 * (V t/V t0)^(-(1+w)) := by
  let f := fun t => (1+w)*Real.log (V t)
  have hf (t : ℝ) : HasDerivAt f ((1+w)*(deriv V t/V t)) t :=
    (((hd t).hasDerivAt.log (hV t).ne').const_mul (1+w))
  have hg (t : ℝ) : HasDerivAt (fun t => ρ t*Real.exp (f t)) 0 t := by
    apply ((hcons t).mul ((hf t).exp)).congr_deriv
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) t t0
  change ρ t * Real.exp (f t) = ρ t0 * Real.exp (f t0) at h
  rw [Real.rpow_def_of_pos (div_pos (hV t) (hV t0)),Real.log_div (hV t).ne' (hV t0).ne']
  have he : (Real.log (V t)-Real.log (V t0)) * -(1+w) = f t0-f t := by dsimp [f];ring
  rw [he,Real.exp_sub]
  field_simp
  linear_combination h

/-- A barotropic component has E(V)=a V^{-w}; taking the volume derivative
in the effective constraint recovers P=wρ. -/
def energy (a w V : ℝ) := a*V^(-w)
def density (a w V : ℝ) := a*V^(-(1+w))

theorem pressure_from_energy (a w : ℝ) {V : ℝ} (hV : 0<V) :
    -(deriv (energy a w) V) = w*density a w V := by
  have h := ((Real.hasDerivAt_rpow_const (p := -w) (.inl hV.ne')).const_mul a).deriv
  change deriv (energy a w) V = _ at h
  rw [h]
  unfold density
  rw [show -w-1= -(1+w) by ring]
  ring

theorem density_from_energy (a w : ℝ) {V : ℝ} (hV : 0<V) :
    energy a w V/V=density a w V := by
  unfold energy density
  rw [show -(1+w)= -w-1 by ring, Real.rpow_sub hV,Real.rpow_one]
  ring

theorem mixed_drift {ι : Type*} [Fintype ι] (w r : ι→ℝ) {γ amp α χ radial stiff : ℝ}
    (hα : 0<α) (hstiff : 0<stiff) (hw : ∀i,-1≤w i) (hr : ∀i,0≤r i)
    (ha : classicalShearFraction γ amp<threshold γ)
    (hn : χ^2=amp^2*stiff) (hbound : radial≤Lr γ*χ^2) :
    -α*(2*stiff+(∑i,(1+w i)*r i)-radial)<0 := by
  have hs := drift_under_bound hα hstiff ha hn hbound
  have hsum : 0≤∑i,(1+w i)*r i := Finset.sum_nonneg (fun i _ => mul_nonneg (by linarith [hw i]) (hr i))
  nlinarith [mul_nonneg hα.le hsum]

/-- Separate dust, radiation or other *nonnegative* components must not go
into the denominator of the shear/stiff sufficient fraction. They cannot
remove the left-edge obstruction. -/
theorem mixed_left_edge (M : Model) (hγ : M.γ=19/80) {B a b d amp stiff soft : ℝ}
    (ht : a+b+d=0) (ha : classicalShearFraction M.γ amp < threshold M.γ)
    (hstiff : 0≤stiff) (hsoft : 0≤soft) (hn : a^2+b^2+d^2=amp^2*stiff)
    (hshell : stiff+soft=W M (B+a) (B+b) (B+d)) : B ≠ -Real.pi/2 := by
  rintro rfl
  have h := integrated_hamiltonian_bound M hγ (-Real.pi/2) a b d ht
  rw [←hshell,left_vacuum_value,hn] at h
  apply forbidden_left_boundary M.γ_pos hstiff ha;linarith

end
end LQG.Phenomenology.MatterTransfer

#print axioms LQG.Phenomenology.MatterTransfer.volume_density_scaling
#print axioms LQG.Phenomenology.MatterTransfer.mixed_left_edge
