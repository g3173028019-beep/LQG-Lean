import LQG.Phenomenology.BianchiAnisotropyCharge
import LQG.Phenomenology.DecemberBasinBarrier

/-! # Dilation, pressure and the true mean phase
The common charge derivative in the log-triad canonical chart must be computed
before using the anisotropic barrier to draw conclusions about time evolution.
The directional derivative below includes all three sine-cosine directions;
there is no replacement by an isotropic Friedmann equation.
-/
namespace LQG.Phenomenology.HamiltonFlow

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.December2026
open scoped BigOperators
noncomputable section

theorem pair_along (M : Model) {x y z : ℝ→ℝ} {t X Y Z : ℝ}
    (hx : HasDerivAt x X t) (hy : HasDerivAt y Y t) (hz : HasDerivAt z Z t) :
    HasDerivAt (fun s => pairTerm M (x s) (y s) (z s))
      (pFirst M (x t) (y t) (z t)*X + pFirst M (y t) (x t) (z t)*Y +
       pLast M (x t) (y t) (z t)*Z) t := by
  have hl := (hx.cos.add hz.cos).const_mul (lorentz M)
  have hr := hy.cos.add hz.cos
  have h := (hx.sin.mul hy.sin).mul ((hasDerivAt_const t (1:ℝ)).sub (hl.mul hr))
  apply h.congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply]
  unfold pFirst pLast
  ring

def weightedGrad (M : Model) (x y z X Y Z : ℝ) : ℝ :=
  grad M x y z*X + grad M y z x*Y + grad M z x y*Z

theorem F_along (M : Model) {x y z : ℝ→ℝ} {t X Y Z : ℝ}
    (hx : HasDerivAt x X t) (hy : HasDerivAt y Y t) (hz : HasDerivAt z Z t) :
    HasDerivAt (fun s => F M (x s) (y s) (z s))
      (weightedGrad M (x t) (y t) (z t) X Y Z) t := by
  apply (((pair_along M hx hy hz).add (pair_along M hy hz hx)).add (pair_along M hz hx hy)).congr_deriv
  unfold weightedGrad grad
  ring

theorem radial_as_grad (M : Model) (B a b d : ℝ) :
    deriv (Wline M B a b d) 1 =
      -C0 M.γ*weightedGrad M (B+a) (B+b) (B+d) a b d := by
  have hl (v : ℝ) : HasDerivAt (fun t : ℝ => B+t*v) v 1 := by
    simpa using ((hasDerivAt_id (1:ℝ)).mul_const v).const_add B
  have hh := ((F_along M (hl a) (hl b) (hl d)).const_mul (-(C0 M.γ))).deriv
  change deriv (Wline M B a b d) 1 = _ at hh
  simpa only [one_mul] using hh

def phaseTrip (M : Model) (u z : Fin 3→ℝ) (i : Fin 3) := holonomyPhase M u z i
def phaseMean (M : Model) (u z : Fin 3→ℝ) : ℝ :=
  (phaseTrip M u z 0+phaseTrip M u z 1+phaseTrip M u z 2)/3

def potScale (M : Model) : ℝ := 1/(8*Real.pi*M.G*M.lam^2)
def normDensity (M : Model) : ℝ := maximumDensity M
def driftScale (M : Model) : ℝ := 4*Real.pi*M.G*M.γ*M.lam*normDensity M

theorem norm_pos (M : Model) : 0<normDensity M := by
  unfold normDensity maximumDensity rhoC
  have h := A_pos M
  positivity [M.G_pos,M.γ_pos,M.lam_pos]

theorem scale_relation (M : Model) : potScale M=normDensity M*C0 M.γ := by
  unfold potScale normDensity maximumDensity rhoC C0 A
  field_simp [Real.pi_ne_zero,M.G_pos.ne',M.γ_pos.ne',M.lam_pos.ne',show 1+M.γ^2≠0 by positivity]

theorem drift_pos (M : Model) : 0<driftScale M := by
  unfold driftScale
  positivity [norm_pos M,Real.pi_pos,M.G_pos,M.γ_pos,M.lam_pos]

theorem chart_along_volume (u : Fin 3→ℝ) (i : Fin 3) :
    HasDerivAt (fun s => chartVolume (translateLeg u i s)) (chartVolume u/2) 0 := by
  simp_rw [translated_volume]
  have hh := ((((hasDerivAt_id (0:ℝ)).const_add (∑j,u j)).div_const 2).exp)
  apply hh.congr_deriv
  simp [chartVolume]
  ring

theorem chart_phase_dilate (M : Model) (u z : Fin 3→ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => phaseTrip M (translateLeg u i s) z j) (-(phaseTrip M u z j)/2) 0 := by
  have hv := chart_along_volume u i
  have hp : 0<chartVolume (translateLeg u i 0) := Real.exp_pos _
  have hh := (hasDerivAt_const (0:ℝ) (M.lam*z j)).div hv hp.ne'
  apply hh.congr_deriv
  have h0 : translateLeg u i 0=u := by funext j;simp [translateLeg]
  rw [h0]
  unfold phaseTrip holonomyPhase
  field_simp [show chartVolume u≠0 from (Real.exp_pos _).ne']
  <;> ring

private theorem gradient_dilation (M : Model) (x y z : ℝ) :
    weightedGrad M x y z (-x/2) (-y/2) (-z/2) = -weightedGrad M x y z x y z/2 := by
  unfold weightedGrad;ring

private theorem product_pressure {V F E : ℝ→ℝ} {t v f e d g : ℝ}
    (hv : HasDerivAt V (v/2) t) (hf : HasDerivAt F (-g/2) t)
    (he : HasDerivAt E e v) (hV : V t=v) (hF : F t=f) :
    HasDerivAt (fun s=>V s*F s/d+E (V s)) (v/2*((1/d)*(f-g)+e)) t := by
  have he' : HasDerivAt E e (V t) := by simpa [hV] using he
  apply (((hv.mul hf).div_const d).add (he'.comp t hv)).congr_deriv
  simp only [hV,hF]
  ring

/-- On a canonical u coordinate line, the Euler derivative hits all three
phases and the pressure, not only the external volume factor. -/
theorem charge_dilation (M : Model) {E : ℝ→ℝ} (u z : Fin 3→ℝ) (i : Fin 3) {e : ℝ}
    (he : HasDerivAt E e (chartVolume u)) :
    let V := chartVolume u
    let x := phaseTrip M u z 0
    let y := phaseTrip M u z 1
    let w := phaseTrip M u z 2
    chargeRate M E u z i = (4*Real.pi*M.G*M.γ)*V*
        (potScale M*(F M x y w - weightedGrad M x y w x y w)+e) := by
  let V:=chartVolume u
  let v:=fun s=>chartVolume (translateLeg u i s)
  let a:=fun j s=>phaseTrip M (translateLeg u i s) z j
  let X:=phaseTrip M u z 0
  let Y:=phaseTrip M u z 1
  let Z:=phaseTrip M u z 2
  have h0 : translateLeg u i 0=u := by funext j;simp [translateLeg]
  have hA (j) : a j 0=phaseTrip M u z j := by simp only [a,h0]
  have hf := F_along M (chart_phase_dilate M u z i 0) (chart_phase_dilate M u z i 1) (chart_phase_dilate M u z i 2)
  change HasDerivAt (fun s=>F M (a 0 s) (a 1 s) (a 2 s))
    (weightedGrad M (a 0 0) (a 1 0) (a 2 0) (-X/2) (-Y/2) (-Z/2)) 0 at hf
  rw [hA,hA,hA] at hf
  change HasDerivAt _ (weightedGrad M X Y Z (-X/2) (-Y/2) (-Z/2)) 0 at hf
  rw [gradient_dilation] at hf
  have hh := (product_pressure (d:=8*Real.pi*M.G*M.lam^2)
    (chart_along_volume u i) hf he (by simp only [h0]) (by change F M (a 0 0) (a 1 0) (a 2 0)=F M X Y Z;rw [hA,hA,hA])).deriv
  change deriv (fun s=>chartHamiltonian M E (translateLeg u i s) z) 0 =
    V/2*(potScale M*(F M X Y Z-weightedGrad M X Y Z X Y Z)+e) at hh
  change (8*Real.pi*M.G*M.γ)*_ = (4*Real.pi*M.G*M.γ)*V*
    (potScale M*(F M X Y Z-weightedGrad M X Y Z X Y Z)+e)
  rw [hh]
  ring

/-- The volume changes by half the sum of triad logarithmic rates.
This holds pointwise for anisotropic canonical trajectories. -/
theorem log_volume (M : Model) (x y z : ℝ) :
    (logTriadRate M x y z+logTriadRate M y z x+logTriadRate M z x y)/2 =
      -4*Real.pi*M.G*M.γ*M.lam*potScale M*weightedGrad M x y z 1 1 1 := by
  unfold logTriadRate potScale weightedGrad
  field_simp [Real.pi_ne_zero,M.G_pos.ne',M.lam_pos.ne']
  <;> ring

theorem volume_along {u : ℝ→Fin 3→ℝ} {t q0 q1 q2 : ℝ}
    (h0 : HasDerivAt (fun s=>u s 0) q0 t)
    (h1 : HasDerivAt (fun s=>u s 1) q1 t)
    (h2 : HasDerivAt (fun s=>u s 2) q2 t) :
    HasDerivAt (fun s=>chartVolume (u s)) (chartVolume (u t)*((q0+q1+q2)/2)) t := by
  simp only [chartVolume,Fin.sum_univ_three]
  exact (((h0.add h1).add h2).div_const 2).exp

/-- Matter density on the dimensionless shell. -/
theorem constraint_shell (M : Model) {E V x y z : ℝ} (hV : 0<V)
    (h : anisotropicConstraint M x y z V E=0) :
    E/V/normDensity M = W M x y z := by
  have hn := norm_pos M
  have hh : V*F M x y z*potScale M+E=0 := by simpa [anisotropicConstraint,potScale,div_eq_mul_inv,mul_assoc] using h
  rw [scale_relation] at hh
  unfold W
  field_simp [hV.ne',hn.ne']
  linear_combination hh

end
end LQG.Phenomenology.HamiltonFlow

#print axioms LQG.Phenomenology.HamiltonFlow.charge_dilation
