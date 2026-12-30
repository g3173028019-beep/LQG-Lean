import LQG.Phenomenology.BianchiFutureShape
import LQG.Phenomenology.InfraredConstraintBranch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The incoming Kasner constants from the actual effective constraint
Along the classical end b_i→0, neither V b_i nor the uncentered charge
has yet been shown to have a limit. Retain the sin(b_i)/b_i factors in
the exact shell and turn it into a quadratic for VB. The contracting
sign selects the Lorentzian massless-scalar Kasner branch. No prior GR
ansatz for a_i(t) and no assumed boundedness of Vb_i are used.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

def irWeight (M:Model):=C0 M.γ/M.γ^2
def irKernel (M:Model) (x y z:ℝ):=
  -(C0 M.γ)*sinc x*sinc y*(1-lorentz M*(cos x+cos z)*(cos y+cos z))
def incomingMean (M:Model) (p:ℝ) (Z:Vec) :=
    sqrt (4*π*M.G*M.γ^2*p^2/3+shape Z/6)
def irCharge (M:Model) (p:ℝ) (Z:Vec) (i:Fin 3):=Z i-center Z-incomingMean M p Z

theorem irWeight_pos (M:Model):0 < irWeight M:=by unfold irWeight C0;positivity [M.γ_pos]
theorem irKernel_zero (M:Model):irKernel M 0 0 0=irWeight M:=by
  simp only [irKernel,sinc_zero,cos_zero,mul_one]
  unfold lorentz irWeight A;field_simp [M.γ_pos.ne'];ring

theorem kernel_factor (M:Model) (x y z:ℝ):
    -(C0 M.γ)*pairTerm M x y z=irKernel M x y z*x*y:=by
  have hs (x:ℝ):sinc x*x=sin x:=by by_cases hx:x=0 <;> simp [hx,sinc_of_ne_zero]
  unfold irKernel pairTerm;rw [←hs x,←hs y];ring

theorem irKernel_limit {l:Filter ℝ} (M:Model) {x y z:ℝ→ℝ}
    (hx:Tendsto x l (𝓝 0)) (hy:Tendsto y l (𝓝 0)) (hz:Tendsto z l (𝓝 0)):
    Tendsto (fun t=>irKernel M (x t) (y t) (z t)) l (𝓝 (irWeight M)):=by
  rw [←irKernel_zero]
  have hC:Continuous (fun a:Phase3=>irKernel M a.1 a.2.1 a.2.2):=by unfold irKernel;fun_prop
  have hh:=(hC.tendsto ((0,0,0):Phase3)).comp (hx.prodMk_nhds (hy.prodMk_nhds hz))
  simpa only [Function.comp_def] using hh

theorem scaled_phase_center (M:Model) {p:ℝ} (u z:ℝ→Vec) (h:∀t,CanonicalAt M (energy p) u z t)
    (s t:ℝ) (i:Fin 3):chartVolume (u t)*phaseTrip M (u t) (z t) i=
      chartVolume (u t)*phaseMean M (u t) (z t)+M.lam*(z s i-center (z s)):=by
  rw [←unchanged_centered_charge M (energy p) u z h i s t,mean_as_ratio]
  unfold phaseTrip holonomyPhase
  field_simp [show chartVolume (u t)≠0 from (exp_pos _).ne'] <;> ring

theorem irMean_closed (M:Model) (p:ℝ) (Z:Vec):
    (p^2/(2*normDensity M)+irWeight M*(M.lam^2*shape Z)/2)/(3*irWeight M)=
       M.lam^2*(4*π*M.G*M.γ^2*p^2/3+shape Z/6):=by
  unfold irWeight normDensity maximumDensity rhoC C0 A
  field_simp [M.G_pos.ne',M.γ_pos.ne',M.lam_pos.ne',pi_ne_zero,show 1+M.γ^2≠0 by positivity]
  <;> ring

theorem incoming_mean_limit {M:Model} {p:ℝ} (hp:p≠0) (u z:ℝ→Vec)
    (h:∀t,CanonicalAt M (energy p) u z t) (s:ℝ)
    (hn:∀t,phaseMean M (u t) (z t)≤0) (hb:∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atBot (𝓝 0)):
    Tendsto (fun t=>chartVolume (u t)*phaseMean M (u t) (z t)) atBot
      (𝓝 (-(M.lam*incomingMean M p (z s)))):=by
  let x:=fun i t=>phaseTrip M (u t) (z t) i
  let V:=fun t=>chartVolume (u t)
  let X:=fun t=>V t*phaseMean M (u t) (z t)
  let w:=fun (i:Fin 3)=>M.lam*(z s i-center (z s))
  let K:=fun i j k t=>irKernel M (x i t) (x j t) (x k t)
  let A:=fun t=>K 0 1 2 t+K 1 2 0 t+K 2 0 1 t
  let B:=fun t=>K 0 1 2 t*(w 0+w 1)+K 1 2 0 t*(w 1+w 2)+K 2 0 1 t*(w 2+w 0)
  let Q:=p^2/(2*normDensity M)
  let C:=fun t=>K 0 1 2 t*(w 0*w 1)+K 1 2 0 t*(w 1*w 2)+K 2 0 1 t*(w 2*w 0)-Q
  let a:=irWeight M
  have ha:0<a:=irWeight_pos M
  have hQ:0<Q:=by dsimp [Q];positivity [norm_pos M,sq_pos_of_ne_zero hp]
  have hw:w 0+w 1+w 2=0:=by dsimp [w,HamiltonFlow.center];ring
  have hs:w 0^2+w 1^2+w 2^2=M.lam^2*shape (z s):=by dsimp [w,shape];ring
  have hpairs:w 0*w 1+w 1*w 2+w 2*w 0= -(M.lam^2*shape (z s))/2:=by
    linear_combination (w 0+w 1+w 2)/2*hw - hs/2
  have hK (i j k:Fin 3):Tendsto (K i j k) atBot (𝓝 a):=irKernel_limit M (hb i) (hb j) (hb k)
  have hA:Tendsto A atBot (𝓝 (3*a)):=by
    rw [show 3*a=a+a+a by ring];exact ((hK 0 1 2).add (hK 1 2 0)).add (hK 2 0 1)
  have hB:Tendsto B atBot (𝓝 0):=by
    rw [show 0=a*(w 0+w 1)+a*(w 1+w 2)+a*(w 2+w 0) by linear_combination -(2*a)*hw]
    exact (((hK 0 1 2).mul_const _).add ((hK 1 2 0).mul_const _)).add ((hK 2 0 1).mul_const _)
  have hC:Tendsto C atBot (𝓝 (-(a*(M.lam^2*shape (z s))/2)-Q)):=by
    rw [show -(a*(M.lam^2*shape (z s))/2)-Q=a*(w 0*w 1)+a*(w 1*w 2)+a*(w 2*w 0)-Q by
      linear_combination -a*hpairs]
    exact ((((hK 0 1 2).mul_const _).add ((hK 1 2 0).mul_const _)).add ((hK 2 0 1).mul_const _)).sub_const Q
  have H (t):A t*X t^2+B t*X t+C t=0:=by
    have he:=constraint_shell M (show 0<V t from exp_pos _) (h t).shell
    rw [density_match] at he
    have HV:V t^2*W M (x 0 t) (x 1 t) (x 2 t)=Q:=by
      change rho (V t) p/normDensity M=W M (x 0 t) (x 1 t) (x 2 t) at he
      rw [←he];dsimp [Q,rho];field_simp [show V t≠0 from (exp_pos _).ne',(norm_pos M).ne']
    have hxy (i j k:Fin 3):V t^2*(-(C0 M.γ)*pairTerm M (x i t) (x j t) (x k t))=
        K i j k t*(X t+w i)*(X t+w j):=by
      rw [kernel_factor]
      have hh (i:Fin 3):V t*x i t=X t+w i:=scaled_phase_center M u z h s t i
      rw [←hh,←hh];dsimp only [K];ring
    unfold W F at HV
    dsimp only [A,B,C]
    linear_combination HV - hxy 0 1 2 - hxy 1 2 0 - hxy 2 0 1
  have hden:0<3*a:=by positivity
  have hneg: -(a*(M.lam^2*shape (z s))/2)-Q<0:=by
    have hh:=mul_nonneg ha.le (mul_nonneg (sq_nonneg M.lam) (shape_nonneg (z s)));linarith
  have HH:=InfraredConstraint.negative_root_limit hden hneg hA hB hC
    (fun t=>(mul_nonpos_of_nonneg_of_nonpos (show 0≤V t from (exp_pos _).le) (hn t))) H
  have he: -(-(a*(M.lam^2*shape (z s))/2)-Q)/(3*a)=M.lam^2*(4*π*M.G*M.γ^2*p^2/3+shape (z s)/6):=by
    rw [←irMean_closed];dsimp only [a,Q];ring
  rw [he,sqrt_mul (sq_nonneg M.lam),sqrt_sq M.lam_pos.le] at HH
  exact HH

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.incoming_mean_limit
