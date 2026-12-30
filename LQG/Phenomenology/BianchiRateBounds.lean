import LQG.Phenomenology.BianchiStiffCharge

/-! # Uniform proper-time control in Thiemann Bianchi I
The logarithmic massless density rate is exactly minus twice the volume
expansion. It stays bounded for all phases even though the phases are
not assumed to have converged. This supplies an essential compactness
input for the sufficient low-shear de Sitter basin.
-/
namespace LQG.Phenomenology.StiffCharge

open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann
open LQG.Phenomenology.December2026 LQG.Phenomenology.HamiltonFlow
noncomputable section

theorem Lpos (M : Model) : 0<lorentz M := by
  unfold lorentz
  positivity [A_pos M,M.γ_pos]

private theorem s2 (x y : ℝ) : |Real.cos x+Real.cos y|≤2 := by
  linarith [abs_add_le (Real.cos x) (Real.cos y),Real.abs_cos_le_one x,Real.abs_cos_le_one y]

private theorem trig_product {x y : ℝ} (hx : |x|≤1) (hy : |y|≤1) : |x*y|≤1 := by
  rw [abs_mul]
  simpa using mul_le_mul hx hy (abs_nonneg _) (by norm_num)

theorem first_bound (M : Model) (x y z : ℝ) : |pFirst M x y z|≤1+6*lorentz M := by
  let L:=lorentz M
  have hL : 0≤L := (Lpos M).le
  have ha : |L*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z)|≤4*L := by
    rw [abs_mul,abs_mul,abs_of_nonneg hL]
    calc
      _ ≤ L*2*2 := mul_le_mul (mul_le_mul_of_nonneg_left (s2 x z) hL) (s2 y z) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hb : |1-L*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z)|≤1+4*L := by
    linarith [abs_sub (1:ℝ) (L*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z)),abs_one (α:=ℝ)]
  have hc : |Real.cos x*Real.sin y*(1-L*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z))|≤1+4*L := by
    rw [abs_mul]
    simpa using mul_le_mul (trig_product (Real.abs_cos_le_one x) (Real.abs_sin_le_one y)) hb (abs_nonneg _) (by norm_num)
  have hd : |Real.sin x*Real.sin y*L*Real.sin x*(Real.cos y+Real.cos z)|≤2*L := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hL]
    calc
      _ ≤ (1*L)*1*2 := by
        apply mul_le_mul _ (s2 y z) (abs_nonneg _) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (trig_product (Real.abs_sin_le_one x)
          (Real.abs_sin_le_one y)) hL) (Real.abs_sin_le_one x) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact (abs_add_le ..).trans (by linarith [hc,hd])

theorem last_bound (M : Model) (x y z : ℝ) : |pLast M x y z|≤4*lorentz M := by
  let L:=lorentz M
  have hL : 0≤L := (Lpos M).le
  have ha : |Real.cos x+Real.cos y+2*Real.cos z|≤4 := by
    have h := abs_add_le (Real.cos x+Real.cos y) (2*Real.cos z)
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    linarith [s2 x y,Real.abs_cos_le_one z]
  unfold pLast
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Lpos M).le]
  calc
    _ ≤ (1*L)*1*4 := by
      apply mul_le_mul _ ha (abs_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (trig_product (Real.abs_sin_le_one x)
        (Real.abs_sin_le_one y)) hL) (Real.abs_sin_le_one z) (abs_nonneg _) (by positivity)
    _ = _ := by dsimp [L];ring

private theorem triangle_three (a b c : ℝ) : |a+b+c|≤|a|+|b|+|c| :=
  (abs_add_le (a+b) c).trans (add_le_add (abs_add_le a b) (le_refl |c|))

theorem grad_bound (M : Model) (x y z : ℝ) : |grad M x y z|≤2+16*lorentz M := by
  unfold grad
  calc
    _ ≤ |pFirst M x y z|+|pLast M y z x|+|pFirst M x z y| := triangle_three _ _ _
    _ ≤ _ := by linarith [first_bound M x y z,last_bound M y z x,first_bound M x z y]

def logRhoBound (M : Model) := 3*(M.γ/M.lam)*(2+16*lorentz M)

theorem uniform_expansion (M : Model) (u z : Fin 3→ℝ) : |2*logVRate M u z|≤logRhoBound M := by
  let C:=M.γ/M.lam*(2+16*lorentz M)
  have htri (x y w : ℝ) : |logTriadRate M x y w| ≤ C := by
    unfold logTriadRate
    rw [abs_mul,abs_div,abs_neg,abs_of_pos M.γ_pos,abs_of_pos M.lam_pos]
    exact mul_le_mul_of_nonneg_left (grad_bound M x y w) (div_pos M.γ_pos M.lam_pos).le
  let x:=phaseTrip M u z 0;let y:=phaseTrip M u z 1;let w:=phaseTrip M u z 2
  let a:=logTriadRate M x y w;let b:=logTriadRate M y w x;let d:=logTriadRate M w x y
  change |2*((a+b+d)/2)|≤_
  rw [show 2*((a+b+d)/2)=a+b+d by ring]
  calc
    _ ≤ |a|+|b|+|d| := triangle_three _ _ _
    _ ≤ C+C+C := add_le_add (add_le_add (htri x y w) (htri y w x)) (htri w x y)
    _ = _ := by dsimp [C,logRhoBound];ring

theorem log_stiff (M : Model) {p V : ℝ} (hp : p≠0) (hV : 0<V) :
    Real.log (stiff M p V)=Real.log (p^2/2/normDensity M)-2*Real.log V := by
  have hh : stiff M p V=(p^2/2/normDensity M)/V^2 := by unfold stiff rho;ring
  rw [hh,Real.log_div (by positivity [norm_pos M,sq_pos_of_ne_zero hp] : p^2/2/normDensity M≠0) (pow_ne_zero _ hV.ne'),
    Real.log_pow];norm_num

theorem log_density_rate (M : Model) {p : ℝ} (hp : p≠0)
    (u z : ℝ→Fin 3→ℝ) (t : ℝ) (h : CanonicalAt M (energy p) u z t) :
    HasDerivAt (fun s=>Real.log (stiff M p (chartVolume (u s))))
      (-2*logVRate M (u t) (z t)) t := by
  have hv : HasDerivAt (fun s=>chartVolume (u s)) (chartVolume (u t)*logVRate M (u t) (z t)) t :=
    volume_along h.u0 h.u1 h.u2
  have hpV : chartVolume (u t)≠0 := (Real.exp_pos _).ne'
  rw [show (fun s=>Real.log (stiff M p (chartVolume (u s)))) =
     (fun s=>Real.log (p^2/2/normDensity M)-2*Real.log (chartVolume (u s))) by
       funext s; exact log_stiff M hp (Real.exp_pos _)]
  apply ((hasDerivAt_const t (Real.log (p^2/2/normDensity M))).sub ((hv.log hpV).const_mul 2)).congr_deriv
  field_simp [hpV]
  ring

end
end LQG.Phenomenology.StiffCharge

#print axioms LQG.Phenomenology.StiffCharge.uniform_expansion
#print axioms LQG.Phenomenology.StiffCharge.log_density_rate
