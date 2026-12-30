import LQG.Phenomenology.BianchiObservableFraction

/-! # Observable shear transfer between the two inequivalent vacua
The attenuation below compares the coefficients of the leading 1/V²
tail, not shear evaluated at two arbitrary coordinate times. The
classical and de Sitter slopes are differentiated from the actual
directional Hamiltonian flow. This is a model-specific corollary and
does not assign an ensemble probability or a universal LQG prediction.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

/-- The normalized outgoing/incoming *directional difference*
coefficient; squared for the shear scalar. -/
def attenuation (M : Model) := (1+4*M.γ^2)/(4*A M)

theorem diagonal_slope (M : Model) (b : ℝ) :
    dH M (b,b,b)= M.γ/M.lam*(lorentz M*(sin b)^4+12*lorentz M*(sin b)^2*(cos b)^2+
      4*lorentz M*(cos b)^4-2*(sin b)^2-(cos b)^2) := by
  let L:=lorentz M;let S:=sin b;let C:=cos b
  let m:=4*L*S*C;let n:=2*L*C^2;let k:= -C*(2*L*S^2-2*L*C^2+1)
  let a:= -3*L*S*C;let u:= -S*(L*S^2+2*L*C^2-2);let e:= -S*C*(L*S^2-L*C^2+1)
  let g:=fun x=>m*(sin x)^2+n*(sin x*cos x)+k*sin x+a*(cos x)^2+u*cos x+e
  have he : (fun r=>hDiff M (r,b,b))=fun r=>M.γ/M.lam*g r:=by
    funext r;unfold hDiff hubbleDir logTriadRate grad pFirst pLast
    dsimp only [g,m,n,k,a,u,e,L,S,C];ring
  have hs:=hasDerivAt_sin b;have hc:=hasDerivAt_cos b
  have hG:= ((((((hs.pow 2).const_mul m).add ((hs.mul hc).const_mul n)).add (hs.const_mul k)).add
    ((hc.pow 2).const_mul a)).add (hc.const_mul u)).add_const e
  have hh:=hDiff_derivative M b b b
  rw [he] at hh
  rw [hh.unique (hG.const_mul (M.γ/M.lam))]
  dsimp only [S,C,m,n,k,a,u,e,L,Pi.mul_apply,Pi.pow_apply,Pi.add_apply]
  ring

theorem deSitter_slope (M : Model) :
    dH M (plusPhase M,plusPhase M,plusPhase M)=attenuation M/(M.γ*M.lam) := by
  let s:=sin (plusPhase M);let c:=cos (plusPhase M)
  have hS:s^2=1/A M:=(plus_root_data M).2.2
  have hC:c^2=1-1/A M:=by linarith [sin_sq_add_cos_sq (plusPhase M)]
  rw [diagonal_slope]
  change M.γ/M.lam*(lorentz M*s^4+12*lorentz M*s^2*c^2+4*lorentz M*c^4-2*s^2-c^2)=_
  rw [show s^4=(s^2)^2 by ring,show c^4=(c^2)^2 by ring,hS,hC]
  unfold lorentz attenuation A
  field_simp [M.lam_pos.ne',M.γ_pos.ne',show 1+M.γ^2≠0 by positivity]
  <;> ring

theorem attenuation_range (M : Model) : 1/4<attenuation M ∧ attenuation M<1 := by
  have h : 0<4*A M:=mul_pos (by norm_num) (A_pos M)
  unfold attenuation
  rw [lt_div_iff₀ h,div_lt_iff₀ h]
  unfold A
  constructor <;> nlinarith [sq_pos_of_pos M.γ_pos]

theorem transfer_coefficients (M : Model) (hg : M.γ=19/80) {p : ℝ} (hp:p≠0)
    (u z : ℝ→Vec) (h : ∀t,CanonicalAt M (energy p) u z t) (t₀ : ℝ)
    (hl : plusPhase M<phaseMean M (u t₀) (z t₀)) (hr : phaseMean M (u t₀) (z t₀)<0)
    (ha : classicalShearFraction M.γ (amplitude M p (z t₀))<threshold M.γ) :
    let Q:=fun t=>(chartVolume (u t))^2*sigma M (u t) (z t)
    let Qminus:=shape (z t₀)/M.γ^2
    Tendsto Q atBot (𝓝 Qminus) ∧ Tendsto Q atTop (𝓝 (attenuation M^2*Qminus)) := by
  obtain ⟨_,bminus,_⟩:=past_classical_vacuum M hg hp u z h t₀ hl hr ha
  obtain ⟨_,bplus,_⟩:=future_deSitter M hg hp u z h t₀ ((plus_root_data M).1.trans hl) hr ha
  refine ⟨shear_coefficient M u z h t₀ bminus,?_⟩
  have hh:=diagonal_shear_coefficient M u z h t₀ bplus
  rw [deSitter_slope,show M.lam*(attenuation M/(M.γ*M.lam))=attenuation M/M.γ by
    field_simp [M.γ_pos.ne',M.lam_pos.ne']] at hh
  convert hh using 1
  congr 1
  ring

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.transfer_coefficients
