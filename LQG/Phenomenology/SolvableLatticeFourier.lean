import LQG.Phenomenology.SolvableQuantumConstraint
import Mathlib.Analysis.Complex.RealDeriv

/-! # The discrete sLQC constraint, not a sine substitution
In ACS arXiv:0710.3565v4, (25)–(29), the physical volume lattice is ν=4nλ.
One sine times differentiation shifts the half-step Fourier character by one;
the true second order returns to the original lattice. Weighting χ by n
recovers the physical Ψ row, including the decoupled zero-volume equation.
This ordering is not the APS proper-time Jacobi operator.
-/
namespace LQG.Phenomenology.SolvableConstraint
open Complex
noncomputable section

/-- Half-step character indexed by r. The original ν lattice selects r=2n. -/
def wave (ell r b : ℝ) := exp (((r:ℂ)*(ell:ℂ)*I)*(b:ℂ))

theorem wave_deriv (ell r b : ℝ) :
    HasDerivAt (wave ell r) (wave ell r b*((r:ℂ)*(ell:ℂ)*I)) b := by
  have h : HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 b := by simpa using! ofRealCLM.hasDerivAt (x:=b)
  simpa [wave] using! (h.const_mul ((r:ℂ)*(ell:ℂ)*I)).cexp

theorem wave_add_label (ell r s b : ℝ) :
    wave ell (r+s) b=wave ell r b*wave ell s b := by
  unfold wave
  rw [←exp_add];congr 1;push_cast;ring

theorem first_sidebands (ell r b : ℝ) :
    wave ell (r+1) b-wave ell (r-1) b =
      2*I*(Real.sin (ell*b):ℂ)*wave ell r b := by
  rw [wave_add_label,show r-1=r+(-1) by ring,wave_add_label]
  unfold wave
  rw [show ((1:ℝ):ℂ)*(ell:ℂ)*I*(b:ℂ)=(↑(ell*b):ℂ)*I by push_cast;ring,
    show ((-1:ℝ):ℂ)*(ell:ℂ)*I*(b:ℂ)=(-(↑(ell*b):ℂ))*I by push_cast;ring,
    exp_mul_I,exp_mul_I,cos_neg,sin_neg,ofReal_sin]
  ring

theorem D_wave {ell : ℝ} (he : 0<ell) (κ r b : ℝ) :
    polymerD ell κ (wave ell r) b=
      ((κ:ℂ)*(r:ℂ)/2)*(wave ell (r+1) b-wave ell (r-1) b) := by
  rw [first_sidebands]
  unfold polymerD
  rw [(wave_deriv ell r b).deriv,real_smul]
  push_cast
  field_simp [show (ell:ℂ)≠0 by exact_mod_cast he.ne']

theorem D_wave_pair (ell κ i j : ℝ) (c d : ℂ) (b : ℝ) :
    polymerD ell κ (fun z=>c*wave ell i z+d*wave ell j z) b =
    c*polymerD ell κ (wave ell i) b+d*polymerD ell κ (wave ell j) b := by
  have h:=((wave_deriv ell i b).const_mul c).add ((wave_deriv ell j b).const_mul d)
  change HasDerivAt (fun z=>c*wave ell i z+d*wave ell j z) _ b at h
  unfold polymerD
  rw [h.deriv,(wave_deriv ell i b).deriv,(wave_deriv ell j b).deriv]
  simp only [real_smul]
  ring

/-- The column at any lattice index n, including the zero mode. -/
theorem D2_volume_mode {ell : ℝ} (he : 0<ell) (κ : ℝ) (n : ℤ) (b : ℝ) :
    polymerD ell κ (polymerD ell κ (wave ell (2*(n:ℝ)))) b =
      (κ:ℂ)^2*((n:ℂ)*((n:ℂ)+1/2)*wave ell (2*((n:ℝ)+1)) b
             -2*(n:ℂ)^2*wave ell (2*(n:ℝ)) b
             +(n:ℂ)*((n:ℂ)-1/2)*wave ell (2*((n:ℝ)-1)) b) := by
  let r:=2*(n:ℝ)
  let c:ℂ:=(κ:ℂ)*(r:ℂ)/2
  have hf : polymerD ell κ (wave ell r)=fun z=>c*wave ell (r+1) z+(-c)*wave ell (r-1) z := by
    funext z;rw [D_wave he];dsimp [c];ring
  change polymerD ell κ (polymerD ell κ (wave ell r)) b = _
  rw [hf,D_wave_pair,D_wave he,D_wave he]
  rw [show r+1+1=2*((n:ℝ)+1) by dsimp [r];ring,
      show r+1-1 =r by ring,show r-1+1=r by ring,
      show r-1-1=2*((n:ℝ)-1) by dsimp [r];ring]
  dsimp [c,r]
  push_cast
  ring

/-- Row of the unweighted χ Jacobi matrix read from the three columns. -/
def chiRow (κ : ℝ) (u : ℤ→ℂ) (n : ℤ) : ℂ :=
  (κ:ℂ)^2*((n+1:ℂ)*((n:ℂ)+1/2)*u (n+1)-2*(n:ℂ)^2*u n
         +(n-1:ℂ)*((n:ℂ)-1/2)*u (n-1))

/-- Physical ν-weighted row of ACS (25), κ²=12πG. -/
def psiRow (κ : ℝ) (v : ℤ→ℂ) (n : ℤ) : ℂ :=
  (κ:ℂ)^2*(n:ℂ)*(((n:ℂ)+1/2)*v (n+1)-2*(n:ℂ)*v n+((n:ℂ)-1/2)*v (n-1))

theorem weight_intertwines (κ : ℝ) (u : ℤ→ℂ) (n : ℤ) :
    (n:ℂ)*chiRow κ u n = psiRow κ (fun m=>(m:ℂ)*u m) n := by
  unfold psiRow chiRow
  push_cast
  ring

theorem zero_mode_of_odd (κ : ℝ) {u : ℤ→ℂ} (hu : u (-1)= -u 1) :
    chiRow κ u 0=0 := by simp [chiRow,hu]

end
end LQG.Phenomenology.SolvableConstraint

#print axioms LQG.Phenomenology.SolvableConstraint.D2_volume_mode
#print axioms LQG.Phenomenology.SolvableConstraint.weight_intertwines
