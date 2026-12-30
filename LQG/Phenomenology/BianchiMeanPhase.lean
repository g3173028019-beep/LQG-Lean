import LQG.Phenomenology.BianchiHamiltonFlow

/-! # Actual autonomous drift of the mean Bianchi phase
Derive the scalar mean-phase equation from the six logarithmic canonical
equations and the matter Hamiltonian. The stiff shear threshold then entails
a strictly negative drift; in particular the threshold is not inferred from
numerical sampling. Constants and the lapse are those of BianchiHamiltonFlow.
-/
namespace LQG.Phenomenology.HamiltonFlow

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.December2026
open scoped BigOperators
noncomputable section

def center (v : Fin 3→ℝ) : ℝ := (v 0+v 1+v 2)/3

theorem mean_as_ratio (M : Model) (u z : Fin 3→ℝ) :
    phaseMean M u z = M.lam*center z/chartVolume u := by
  unfold phaseMean phaseTrip holonomyPhase center
  ring

def logVRate (M : Model) (u z : Fin 3→ℝ) : ℝ :=
  let x:=phaseTrip M u z 0
  let y:=phaseTrip M u z 1
  let w:=phaseTrip M u z 2
  (logTriadRate M x y w+logTriadRate M y w x+logTriadRate M w x y)/2

def radialAt (M : Model) (u z : Fin 3→ℝ) : ℝ :=
  let B := phaseMean M u z
  deriv (Wline M B (phaseTrip M u z 0-B) (phaseTrip M u z 1-B) (phaseTrip M u z 2-B)) 1

theorem centered_grad (M : Model) (u z : Fin 3→ℝ) :
    let x:=phaseTrip M u z 0
    let y:=phaseTrip M u z 1
    let w:=phaseTrip M u z 2
    let B:=phaseMean M u z
    radialAt M u z = -C0 M.γ*(weightedGrad M x y w x y w-B*weightedGrad M x y w 1 1 1) := by
  dsimp only [radialAt]
  rw [radial_as_grad]
  simp only [add_sub_cancel]
  unfold weightedGrad
  ring

structure CanonicalAt (M : Model) (E : ℝ→ℝ) (u z : ℝ→Fin 3→ℝ) (t : ℝ) : Prop where
  u0 : HasDerivAt (fun s=>u s 0) (logTriadRate M (phaseTrip M (u t) (z t) 0)
    (phaseTrip M (u t) (z t) 1) (phaseTrip M (u t) (z t) 2)) t
  u1 : HasDerivAt (fun s=>u s 1) (logTriadRate M (phaseTrip M (u t) (z t) 1)
    (phaseTrip M (u t) (z t) 2) (phaseTrip M (u t) (z t) 0)) t
  u2 : HasDerivAt (fun s=>u s 2) (logTriadRate M (phaseTrip M (u t) (z t) 2)
    (phaseTrip M (u t) (z t) 0) (phaseTrip M (u t) (z t) 1)) t
  zRate : ∀i, HasDerivAt (fun s=>z s i) (chargeRate M E (u t) (z t) i) t
  shell : chartHamiltonian M E (u t) (z t)=0

theorem center_along {M : Model} {E : ℝ→ℝ} {u z : ℝ→Fin 3→ℝ} {t : ℝ}
    (h : CanonicalAt M E u z t) :
    HasDerivAt (fun s=>center (z s)) (chargeRate M E (u t) (z t) 0) t := by
  apply ((((h.zRate 0).add (h.zRate 1)).add (h.zRate 2)).div_const 3).congr_deriv
  rw [equal_charge_rates M E (u t) (z t) 1 0, equal_charge_rates M E (u t) (z t) 2 0]
  ring

theorem phase_along {M : Model} {E : ℝ→ℝ} {u z : ℝ→Fin 3→ℝ} {t : ℝ}
    (h : CanonicalAt M E u z t) :
    HasDerivAt (fun s=>phaseMean M (u s) (z s))
      (M.lam/chartVolume (u t)*chargeRate M E (u t) (z t) 0 -
        phaseMean M (u t) (z t)*logVRate M (u t) (z t)) t := by
  have hv : HasDerivAt (fun s=>chartVolume (u s)) (chartVolume (u t)*logVRate M (u t) (z t)) t :=
    volume_along h.u0 h.u1 h.u2
  have hp : chartVolume (u t)≠0 := (Real.exp_pos _).ne'
  simp_rw [mean_as_ratio]
  apply (((center_along h).const_mul M.lam).div hv hp).congr_deriv
  field_simp [hp]

private theorem mean_drift_algebra {lam V C K P I c G d x B f e F0 : ℝ}
    (hV : V ≠ 0) (hI : I≠0) (hc : c=I*P)
    (hz : C=K*V*(c*(f-G)+e)) (hv : x= -(K*lam)*c*d)
    (hr : F0= -P*(G-B*d)) :
    lam/V*C-B*x= -(K*lam*I)*(-P*f-e/I-F0) := by
  rw [hz,hv,hr,hc]
  field_simp [hI,hV]
  ring

theorem physical_mean_phase {M : Model} {E : ℝ→ℝ} {u z : ℝ→Fin 3→ℝ} {t e : ℝ}
    (h : CanonicalAt M E u z t) (he : HasDerivAt E e (chartVolume (u t))) :
    HasDerivAt (fun s=>phaseMean M (u s) (z s))
      (-driftScale M*((E (chartVolume (u t))/chartVolume (u t)-e)/normDensity M -
        radialAt M (u t) (z t))) t := by
  let U:=u t
  let Z:=z t
  let V:=chartVolume U
  let X:=phaseTrip M U Z 0
  let Y:=phaseTrip M U Z 1
  let T:=phaseTrip M U Z 2
  let B:=phaseMean M U Z
  have hp : 0<V := Real.exp_pos _
  have hh : anisotropicConstraint M X Y T V (E V)=0 := h.shell
  have hs := constraint_shell M hp hh
  change E V/V/normDensity M = -(C0 M.γ)*F M X Y T at hs
  apply (phase_along h).congr_deriv
  change M.lam/V*chargeRate M E U Z 0-B*logVRate M U Z = -driftScale M*((E V/V-e)/normDensity M-radialAt M U Z)
  rw [sub_div,hs]
  apply mean_drift_algebra (d:=weightedGrad M X Y T 1 1 1) (hV:=hp.ne') (hI:=(norm_pos M).ne') (hc:=scale_relation M)
  · exact charge_dilation M U Z 0 he
  · change (logTriadRate M X Y T+logTriadRate M Y T X+logTriadRate M T X Y)/2=_
    rw [log_volume]
    ring
  · exact centered_grad M U Z

end
end LQG.Phenomenology.HamiltonFlow

#print axioms LQG.Phenomenology.HamiltonFlow.physical_mean_phase
