import LQG.Canonical.CandyHamiltonian
import Mathlib.LinearAlgebra.CrossProduct

/-! # Exact candy-graph area acceleration on physical spinors
Evaluate the spinor Poisson polynomials on the conjugate real slice. Boundary areas
enter through the squared norm of the *actual sum of Pauli fluxes*, and the two
bulk-link endpoint norm-matching equations are the only matching input.
The nested Poisson brackets recover the two decoupled area accelerations of
https://arxiv.org/pdf/2601.21644v2 , §II.C (fixed external legs and constant couplings).
They are not the Hamiltonian of a general graph or continuum Lorentzian GR. -/
namespace LQG.Canonical.Candy.Spinor
open Matrix MvPolynomial ComplexConjugate
noncomputable section

abbrev State := ℕ → ℂ

def physEval (u : State) : P →+* ℂ := MvPolynomial.eval
  (fun j => if j%2 = 0 then u (j/2) else conj (u (j/2)))

@[simp] theorem eval_z (u : State) (j : ℕ) : physEval u (z j) = u j := by
  rw [physEval, z, MvPolynomial.eval_X]
  simp

@[simp] theorem eval_zb (u : State) (j : ℕ) : physEval u (zb j) = conj (u j) := by
  rw [physEval, zb, MvPolynomial.eval_X]
  rw [show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega]
  simp

@[simp] theorem eval_coeff (u : State) (c : ℂ) : physEval u (C c) = c := MvPolynomial.eval_C _

def area (u : State) (n : ℕ) : ℝ := (Complex.normSq (u n) + Complex.normSq (u (n+1))) / 2

def flux (u : State) (n : ℕ) : Fin 3 → ℝ :=
  ![(conj (u n)*u (n+1)).re, (conj (u n)*u (n+1)).im,
    (Complex.normSq (u n) - Complex.normSq (u (n+1)))/2]

def boundSq (u : State) (n : ℕ) : ℝ := (flux u n + flux u (n+2)) ⬝ᵥ (flux u n + flux u (n+2))
def overlap (u : State) (n : ℕ) : ℂ := conj (u n)*u (n+2) + conj (u (n+1))*u (n+3)
def wedge (u : State) (n : ℕ) : ℂ := u n*u (n+3) - u (n+1)*u (n+2)

local macro "pauli_ring" : tactic =>
  `(tactic| (simp only [area, flux, boundSq, overlap, wedge, vec3_dotProduct, cons_val,
     Pi.add_apply, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
     Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
     Complex.sub_re, Complex.sub_im, Nat.add_assoc, Nat.reduceAdd] <;> ring))

theorem flux_area (u : State) (n : ℕ) : flux u n ⬝ᵥ flux u n = (area u n)^2 := by pauli_ring

theorem overlap_boundary (u : State) (n : ℕ) :
    Complex.normSq (overlap u n) = boundSq u n - (area u n - area u (n+2))^2 := by pauli_ring

theorem wedge_boundary (u : State) (n : ℕ) :
    Complex.normSq (wedge u n) = (area u n + area u (n+2))^2 - boundSq u n := by pauli_ring

theorem eval_nrm (u : State) (n : ℕ) : physEval u (nrm n) = ((2*area u n : ℝ) : ℂ) := by
  simp only [nrm, map_add, map_mul, eval_z, eval_zb, area, mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  rw [mul_comm (conj (u n)) _, mul_comm (conj (u (n+1))) _, Complex.mul_conj, Complex.mul_conj]
  push_cast; ring

theorem eval_Eprod (u : State) (n : ℕ) : physEval u (localE n * localEb n) =
    (Complex.normSq (overlap u n) : ℂ) := by
  have he : physEval u (localE n) = overlap u n := by simp [localE,overlap]
  have hb : physEval u (localEb n) = conj (overlap u n) := by simp [localEb,overlap]
  rw [map_mul, he, hb, Complex.mul_conj]

theorem eval_Fprod (u : State) (n : ℕ) : physEval u (localF n * localFb n) =
    (Complex.normSq (wedge u n) : ℂ) := by
  have he : physEval u (localF n) = wedge u n := by simp [localF,wedge]
  have hb : physEval u (localFb n) = conj (wedge u n) := by simp [localFb,wedge]
  rw [map_mul, he, hb, Complex.mul_conj]

def totalArea (u : State) : ℝ := area u 0 + area u 2
def diffArea (u : State) : ℝ := area u 0 - area u 2
def meanB2 (u : State) : ℝ := (boundSq u 0 + boundSq u 4)/2

def matched (u : State) : Prop := area u 4=area u 0 ∧ area u 6=area u 2

theorem eval_Ebracket (u : State) (hm : matched u) :
    physEval u (W E Eb) = ((4*diffArea u*(meanB2 u-(diffArea u)^2) : ℝ) : ℂ) := by
  rw [E_self_bracket, map_add, map_mul (physEval u) (nrm 0 - nrm 2) _,
    map_mul (physEval u) (nrm 4 - nrm 6) _, eval_Eprod, eval_Eprod]
  simp only [map_sub, eval_nrm, overlap_boundary, Nat.reduceAdd, hm.1, hm.2, diffArea, meanB2]
  push_cast; ring

theorem eval_Fbracket (u : State) (hm : matched u) :
    physEval u (W F Fb) = ((4*totalArea u*((totalArea u)^2-meanB2 u) : ℝ) : ℂ) := by
  rw [F_self_bracket, map_add, map_mul (physEval u) (nrm 0 + nrm 2) _,
    map_mul (physEval u) (nrm 4 + nrm 6) _, eval_Fprod, eval_Fprod]
  simp only [map_add, eval_nrm, wedge_boundary, Nat.reduceAdd, hm.1, hm.2, totalArea, meanB2]
  push_cast; ring

/-- The Poisson-polynomial bracket acts on doubled area; divide by 2 to restore
the physical area in the final equation. The two laws are computed on the same
Hamiltonian, rather than starting from an assumed reduced ODE. -/
theorem matched_area_accelerations (u : State) (hm : matched u) (α β : ℂ) :
    physEval u (bracket (bracket total2 (H α β)) (H α β)) / 2 =
       ((8*Complex.normSq β*totalArea u*((totalArea u)^2-meanB2 u) : ℝ) : ℂ) ∧
    physEval u (bracket (bracket diff2 (H α β)) (H α β)) / 2 =
       ((-8*Complex.normSq α*diffArea u*(meanB2 u-(diffArea u)^2) : ℝ) : ℂ) := by
  constructor
  · rw [total_accel, map_mul, eval_coeff, eval_Fbracket u hm, mul_assoc 4 β, Complex.mul_conj]
    push_cast; ring
  · rw [diff_accel, map_mul, eval_coeff, eval_Ebracket u hm, mul_assoc (-4) α, Complex.mul_conj]
    push_cast; ring

#print axioms flux_area
#print axioms overlap_boundary
#print axioms matched_area_accelerations
end
end LQG.Canonical.Candy.Spinor
