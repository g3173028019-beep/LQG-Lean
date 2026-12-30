import LQG.Phenomenology.BianchiMeanPhase

/-! # The conserved stiffness-normalized shear amplitude
The project does not assume a fixed amplitude later in the solution.
This leaf derives it from canonical charge differences at one reference
time, along with the full dynamical drift inequality and branch barrier.
-/
namespace LQG.Phenomenology.StiffCharge

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
open LQG.Phenomenology.December2026 LQG.Phenomenology.HamiltonFlow
noncomputable section

def energy (p V : ℝ) := p^2/(2*V)
def stiff (M : Model) (p V : ℝ) := rho V p/normDensity M
def shape (z : Fin 3→ℝ) := (z 0-center z)^2+(z 1-center z)^2+(z 2-center z)^2
def amplitude (M : Model) (p : ℝ) (z : Fin 3→ℝ) : ℝ :=
  Real.sqrt (2*normDensity M*M.lam^2*shape z/p^2)

theorem stiff_pos (M : Model) {V p : ℝ} (hV : 0<V) (hp : p≠0) : 0<stiff M p V := by
  unfold stiff rho
  positivity [norm_pos M,sq_pos_of_ne_zero hp]
theorem energy_deriv (p : ℝ) {V : ℝ} (hV : 0<V) :
    HasDerivAt (energy p) (-(rho V p)) V := by
  have h := (hasDerivAt_const V (p^2)).div ((hasDerivAt_id V).const_mul 2) (by positivity : (2:ℝ)*V ≠ 0)
  apply h.congr_deriv
  unfold rho
  simp only [id_eq]
  field_simp [hV.ne']
  ring

theorem density_match (p V : ℝ) : energy p V/V=rho V p := by
  unfold energy rho;ring

theorem shape_nonneg (z : Fin 3→ℝ) : 0≤shape z := by unfold shape;positivity

theorem unchanged_centered_charge (M : Model) (E : ℝ→ℝ) (u z : ℝ→Fin 3→ℝ)
    (h : ∀t,CanonicalAt M E u z t) (i : Fin 3) (s t : ℝ) :
    z t i-center (z t)=z s i-center (z s) := by
  have hc (j : Fin 3) := conserved_charge M E u z (fun i t=>(h t).zRate i) i j s t
  unfold center
  linarith [hc 0,hc 1,hc 2]

theorem conserved_shape (M : Model) (E : ℝ→ℝ) (u z : ℝ→Fin 3→ℝ)
    (h : ∀t,CanonicalAt M E u z t) (s t : ℝ) : shape (z t)=shape (z s) := by
  unfold shape
  rw [unchanged_centered_charge M E u z h 0 s t,unchanged_centered_charge M E u z h 1 s t,
      unchanged_centered_charge M E u z h 2 s t]

theorem phase_shape (M : Model) (u z : Fin 3→ℝ) :
    shape (phaseTrip M u z)=(M.lam/chartVolume u)^2*shape z := by
  unfold shape center phaseTrip holonomyPhase
  ring

theorem conserved_amplitude (M : Model) {p : ℝ} (hp : p≠0) (u z : ℝ→Fin 3→ℝ)
    (h : ∀t,CanonicalAt M (energy p) u z t) (t0 t : ℝ) :
    shape (phaseTrip M (u t) (z t))=(amplitude M p (z t0))^2*stiff M p (chartVolume (u t)) := by
  have nn : 0≤2*normDensity M*M.lam^2*shape (z t0)/p^2 := by
    positivity [norm_pos M,shape_nonneg (z t0)]
  rw [phase_shape,conserved_shape M (energy p) u z h t0 t]
  unfold amplitude stiff rho
  rw [Real.sq_sqrt nn]
  field_simp [hp,(norm_pos M).ne',show chartVolume (u t)≠0 from (Real.exp_pos _).ne']
  <;> ring

theorem phase_tracefree (M : Model) (u z : Fin 3→ℝ) :
    (phaseTrip M u z 0-phaseMean M u z)+(phaseTrip M u z 1-phaseMean M u z)+
    (phaseTrip M u z 2-phaseMean M u z)=0 := by unfold phaseMean;ring

theorem actual_radial_bound (M : Model) (hg : M.γ=19/80) (u z : Fin 3→ℝ) :
    radialAt M u z≤Lr M.γ*shape (phaseTrip M u z) := by
  let B:=phaseMean M u z
  exact hamiltonian_uniform_radial M hg B _ _ _ (phase_tracefree M u z)

theorem massless_mean_drift (M : Model) (p : ℝ) (u z : ℝ→Fin 3→ℝ) (t : ℝ)
    (h : CanonicalAt M (energy p) u z t) :
    deriv (fun t=>phaseMean M (u t) (z t)) t =
      -driftScale M*(2*stiff M p (chartVolume (u t))-radialAt M (u t) (z t)) := by
  have hh := (physical_mean_phase h (energy_deriv p (show 0<chartVolume (u t) from Real.exp_pos _))).deriv
  rw [hh,density_match]
  unfold stiff
  ring

/-- The comparison coefficient is a strict positive constant fixed by the
initial charges and the conserved scalar momentum whenever the threshold
is strict. There is no derivative assumption on B beyond Hamilton's equations. -/
theorem actual_threshold_drift (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp : p≠0)
    (u z : ℝ→Fin 3→ℝ) (h : ∀t,CanonicalAt M (energy p) u z t) (t0 t : ℝ) :
    let amp:=amplitude M p (z t0)
    let c:=driftScale M*(2-Lr M.γ*amp^2)
    classicalShearFraction M.γ amp<threshold M.γ →
      0<c ∧ deriv (fun s=>phaseMean M (u s) (z s)) t ≤ -c*stiff M p (chartVolume (u t)) := by
  dsimp only
  intro hfrac
  have ha := (fraction_iff_drift _ _).mp hfrac
  have hc := conserved_amplitude M hp u z h t0 t
  have hr := actual_radial_bound M hg (u t) (z t)
  have hn := drift_pos M
  rw [hc] at hr
  rw [massless_mean_drift M p u z t (h t)]
  refine ⟨mul_pos hn (by linarith),?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hr hn.le]

theorem actual_forbidden_edge (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp : p≠0)
    (u z : ℝ→Fin 3→ℝ) (h : ∀t,CanonicalAt M (energy p) u z t) (t0 t : ℝ)
    (ha : classicalShearFraction M.γ (amplitude M p (z t0))<threshold M.γ) :
    phaseMean M (u t) (z t)≠ -Real.pi/2 := by
  let U:=u t;let Z:=z t
  let B:=phaseMean M U Z
  have hpV : 0<chartVolume U := Real.exp_pos _
  let x:=phaseTrip M U Z 0;let y:=phaseTrip M U Z 1;let d:=phaseTrip M U Z 2
  let r:=stiff M p (chartVolume U)
  have shell : anisotropicConstraint M x y d (chartVolume U) (energy p (chartVolume U))=0 := (h t).shell
  have hs := constraint_shell M hpV shell
  rw [density_match] at hs
  have h1 : (x-B)+(y-B)+(d-B)=0 := phase_tracefree M U Z
  have h2 : (x-B)^2+(y-B)^2+(d-B)^2=(amplitude M p (z t0))^2*r :=
    conserved_amplitude M hp u z h t0 t
  have h3 : r=W M (B+(x-B)) (B+(y-B)) (B+(d-B)) := by simpa only [r,stiff,add_sub_cancel] using hs
  exact cannot_meet_left_edge M hg (B:=B) (a:=x-B) (b:=y-B) (d:=d-B) (amp:=amplitude M p (z t0))
    (ρr:=r) h1 ha (stiff_pos M hpV hp).le h2 h3

end
end LQG.Phenomenology.StiffCharge

#print axioms LQG.Phenomenology.StiffCharge.actual_threshold_drift
#print axioms LQG.Phenomenology.StiffCharge.actual_forbidden_edge
