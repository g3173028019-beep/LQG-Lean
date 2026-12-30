import LQG.Phenomenology.BianchiAsymmetricBounce
import LQG.Phenomenology.BianchiInfraredShear

/-! # The canonical charge fraction is the limit of observed shear
Gan et al. (2604.08912v2), §III.1 and Eq. (33). At finite density the
ratio built from actual Hubble-rate differences is not declared equal to
a constant. Its true past limit is calculated. This makes the sufficient
threshold a statement about a physical observable, including axisymmetric
and isotropic data, not only a parameter assigned to initial conditions.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

def sigma (M : Model) (u z : Vec) : ℝ :=
  shear M (phaseTrip M u z 0) (phaseTrip M u z 1) (phaseTrip M u z 2)
def physicalFraction (M : Model) (p : ℝ) (u z : Vec) :=
  sigma M u z/(sigma M u z+16*Real.pi*M.G*rho (chartVolume u) p)

theorem charge_gap_normalized (M : Model) {p : ℝ} (u z : ℝ→Vec)
    (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ) (i j : Fin 3) (t : ℝ) :
    chartVolume (u t)*(phaseTrip M (u t) (z t) i-phaseTrip M (u t) (z t) j)=M.lam*(z t₀ i-z t₀ j) := by
  change chartVolume _*(holonomyPhase M _ _ i-holonomyPhase M _ _ j)=_
  rw [phase_gap_identity M (energy p) u z (fun i t=>(h t).zRate i) i j t₀ t]
  field_simp [show chartVolume (u t)≠0 from (exp_pos _).ne']

theorem diagonal_shear_coefficient (M : Model) {p : ℝ} (u z : ℝ→Vec)
    (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    {β : ℝ} {l : Filter ℝ} (hl : ∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) l (𝓝 β)) :
    Tendsto (fun t=>(chartVolume (u t))^2*sigma M (u t) (z t)) l (𝓝 (shape (z t₀)*(M.lam*dH M (β,β,β))^2)) := by
  let b:=fun i t=>phaseTrip M (u t) (z t) i
  let V:=fun t=>chartVolume (u t)
  let Z:=z t₀
  let hs:=fun i j k t=>hubbleDir M (b i t) (b j t) (b k t)
  have hd (i j k) : Tendsto (fun t=>V t*(hs i j k t-hs j k i t)) l (𝓝 ((Z i-Z j)*(M.lam*dH M (β,β,β)))):=by
    have he:=scaled_gap_limit M (hl i) (hl j) (hl k) (charge_gap_normalized M u z h t₀ i j)
    rw [show M.lam*(Z i-Z j)*dH M (β,β,β)=(Z i-Z j)*(M.lam*dH M (β,β,β)) by ring] at he
    exact he
  have hthree:=((((hd 0 1 2).pow 2).add ((hd 1 2 0).pow 2)).add ((hd 2 0 1).pow 2)).div_const 3
  convert hthree using 1
  · funext t;unfold sigma shear;dsimp only [V,hs,b,Pi.pow_apply,Pi.add_apply]
    ring
  · congr 1
    unfold shape HamiltonFlow.center
    dsimp only [Z];ring

theorem shear_coefficient (M : Model) {p : ℝ} (u z : ℝ→Vec)
    (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    {l : Filter ℝ} (hl : ∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) l (𝓝 0)) :
    Tendsto (fun t=>(chartVolume (u t))^2*sigma M (u t) (z t)) l (𝓝 (shape (z t₀)/M.γ^2)) := by
  have he:=diagonal_shear_coefficient M u z h t₀ hl
  rw [origin_slope,show M.lam*(1/(M.γ*M.lam))=1/M.γ by field_simp [M.γ_pos.ne',M.lam_pos.ne']] at he
  simpa [div_eq_mul_inv] using he

theorem charge_ratio_identity (M : Model) {p : ℝ} (hp : p≠0) (z : Vec) :
    classicalShearFraction M.γ (amplitude M p z) =
       (shape z/M.γ^2)/(shape z/M.γ^2+8*Real.pi*M.G*p^2) := by
  have hh:0≤2*normDensity M*M.lam^2*shape z/p^2:=by positivity [norm_pos M,shape_nonneg z]
  unfold classicalShearFraction amplitude
  rw [sq_sqrt hh]
  have hd:2*(1+M.γ^2)/3*(2*normDensity M*M.lam^2*shape z/p^2)=
      shape z/(8*Real.pi*M.G*M.γ^2*p^2):=by
    unfold normDensity maximumDensity rhoC A
    field_simp [Real.pi_ne_zero,M.G_pos.ne',M.γ_pos.ne',M.lam_pos.ne',hp,
      show 1+M.γ^2≠0 by positivity]
    <;> ring
  rw [hd]
  have ha:0<8*Real.pi*M.G*M.γ^2*p^2:=by positivity [M.G_pos,M.γ_pos,sq_pos_of_ne_zero hp,Real.pi_pos]
  have hb:0<shape z/M.γ^2+8*Real.pi*M.G*p^2:=by positivity [shape_nonneg z,M.G_pos,sq_pos_of_ne_zero hp,Real.pi_pos]
  have hc:0<1+shape z/(8*Real.pi*M.G*M.γ^2*p^2):=by positivity [shape_nonneg z]
  field_simp [ha.ne',hb.ne',hc.ne',M.γ_pos.ne',hp,M.G_pos.ne',Real.pi_ne_zero]
  <;> ring

theorem measured_shear_fraction (M : Model) {p : ℝ} (hp : p≠0) (u z : ℝ→Vec)
    (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    {l : Filter ℝ} (hl : ∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) l (𝓝 0)) :
    Tendsto (fun t=>physicalFraction M p (u t) (z t)) l
      (𝓝 (classicalShearFraction M.γ (amplitude M p (z t₀)))) := by
  let V:=fun t=>chartVolume (u t)
  let S:=fun t=>sigma M (u t) (z t)
  let C:=8*Real.pi*M.G*p^2
  have hC:0<C:=by unfold C;positivity [Real.pi_pos,M.G_pos,sq_pos_of_ne_zero hp]
  have hden:0<shape (z t₀)/M.γ^2+C:=add_pos_of_nonneg_of_pos (div_nonneg (shape_nonneg _) (sq_nonneg _)) hC
  have hs:=shear_coefficient M u z h t₀ hl
  have hratio:= hs.div (hs.add_const C) hden.ne'
  have he (t) : physicalFraction M p (u t) (z t)=V t^2*S t/(V t^2*S t+C) := by
    have hv:V t≠0:=(exp_pos _).ne'
    unfold physicalFraction rho
    change S t/(S t+16*Real.pi*M.G*(p^2/(2*V t^2)))=_
    have hD : S t+16*Real.pi*M.G*(p^2/(2*V t^2))=(V t^2*S t+C)/V t^2:=by unfold C;field_simp [hv];ring
    rw [hD,div_div_eq_mul_div];ring
  simp_rw [he]
  rw [charge_ratio_identity M hp]
  exact hratio

/-- On the actual sufficient-basin trajectories this is the observed past
fraction. No asymptotic assumption on real Hubble rate differences. -/
theorem incoming_fraction (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp:p≠0)
    (u z : ℝ→Vec) (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    (hl : plusPhase M<phaseMean M (u t₀) (z t₀)) (hr : phaseMean M (u t₀) (z t₀)<0)
    (ha : classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ) :
    Tendsto (fun t=>physicalFraction M p (u t) (z t)) atBot
      (𝓝 (classicalShearFraction M.γ (amplitude M p (z t₀)))) :=
  measured_shear_fraction M hp u z h t₀ (past_classical_vacuum M hg hp u z h t₀ hl hr ha).2.1

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.shear_coefficient
#print axioms LQG.Phenomenology.CanonicalLife.incoming_fraction
