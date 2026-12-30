/-
Copyright 2026 The Lightlike contributors. SPDX-License-Identifier: Apache-2.0.
Source: LightLikeProject/lightlike at v0.3.0, 943fc92b27b97bf6ec0eee15532bb900c412a3f6,
Spacetime/Curvature.lean and Canonical/ADM.lean. Full license in notes/lane-canonical.md.
Changes: selected declarations only; moved into LQG.Canonical.Vendor.Lightlike to
avoid namespace conflict should the user install the full upstream package. Removed
unrelated imports/manifold layer; checked on Lean 4.37.1, original Lean 4.35.0.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt

namespace LQG.Canonical.Vendor.Lightlike
open Matrix
noncomputable section
variable {n : ℕ}

def pd (k : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single k 1)

def christoffel (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ i l *
    (pd j (fun y => g y l k) x + pd k (fun y => g y l j) x - pd l (fun y => g y j k) x)

def riemann (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ρ σ μ ν : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  pd μ (christoffel g ρ ν σ) x - pd ν (christoffel g ρ μ σ) x +
    ∑ l, (christoffel g ρ μ l x * christoffel g l ν σ x -
      christoffel g ρ ν l x * christoffel g l μ σ x)

def ricci (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (σ ν : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ ρ, riemann g ρ σ ρ ν x

def scalarCurvature (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ σ, ∑ ν, (g x)⁻¹ σ ν * ricci g σ ν x

lemma pd_const (k : Fin n) (c : ℝ) (x : Fin n → ℝ) : pd k (fun _ => c) x = 0 := by
  simp [pd]

lemma christoffel_const (G : Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n) :
    christoffel (fun _ => G) i j k = fun _ => 0 := by
  funext x
  simp [christoffel, pd_const]

lemma riemann_const (G : Matrix (Fin n) (Fin n) ℝ) (ρ σ μ ν : Fin n) (x : Fin n → ℝ) :
    riemann (fun _ => G) ρ σ μ ν x = 0 := by
  simp [riemann, christoffel_const, pd_const]

lemma ricci_eq_zero_of_riemann_eq_zero {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (h : ∀ ρ σ μ ν, riemann g ρ σ μ ν x = 0) (σ ν : Fin n) :
    ricci g σ ν x = 0 :=
  Finset.sum_eq_zero fun _ _ => h _ _ _ _

lemma scalarCurvature_eq_zero_of_riemann_eq_zero {g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (h : ∀ ρ σ μ ν, riemann g ρ σ μ ν x = 0) : scalarCurvature g x = 0 := by
  simp [scalarCurvature, ricci_eq_zero_of_riemann_eq_zero h]

namespace Canonical
variable {d : ℕ}

abbrev TensorField (d : ℕ) := (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ

def kineticDensity (h π : TensorField d) (x : Fin d → ℝ) : ℝ :=
  ((h x * π x * h x * π x).trace - (1 / ((d : ℝ) - 1)) * ((h x * π x).trace) ^ 2) / Real.sqrt (h x).det

def hamiltonianDensity (h π : TensorField d) (x : Fin d → ℝ) : ℝ :=
  kineticDensity h π x - Real.sqrt (h x).det * scalarCurvature h x

end Canonical
#print axioms riemann_const
#print axioms scalarCurvature_eq_zero_of_riemann_eq_zero
end
end LQG.Canonical.Vendor.Lightlike
