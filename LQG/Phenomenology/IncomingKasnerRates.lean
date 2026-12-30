import LQG.Phenomenology.IncomingKasnerConstraint

/-! # Actual directional Hubble coefficients on the incoming Kasner branch
After identifying the limiting canonical charges from the constraint,
factor the three *actual velocity* components to first order with
continuous sinc kernels. This proceeds directly through the Hamilton
vector field, including the separately regulated Lorentzian term.
-/
namespace LQG.Phenomenology.CanonicalLife
open LQG.Phenomenology.FlatFLRW LQG.Phenomenology.Thiemann LQG.Phenomenology.HamiltonFlow
open LQG.Phenomenology.StiffCharge LQG.Phenomenology.December2026 Real Set Filter
open scoped Topology
noncomputable section

def firstIR (M:Model) (b:Phase3):=sinc b.2.1*
    (cos b.1*(1-lorentz M*(cos b.1+cos b.2.2)*(cos b.2.1+cos b.2.2))+
       sin b.1*lorentz M*sin b.1*(cos b.2.1+cos b.2.2))
def lastIR (M:Model) (b:Phase3):=sinc b.2.2*(sin b.1*sin b.2.1*lorentz M*(cos b.1+cos b.2.1+2*cos b.2.2))

theorem sinc_times (x:ℝ):x*sinc x=sin x:=by by_cases hx:x=0 <;> simp [hx,sinc_of_ne_zero,mul_comm x]

theorem grad_factor (M:Model) (x y z:ℝ):
    grad M x y z=y*firstIR M (x,y,z)+x*lastIR M (y,z,x)+z*firstIR M (x,z,y):=by
  unfold grad pFirst pLast firstIR lastIR
  dsimp only
  simp only [←mul_assoc,sinc_times]
  ring

theorem kernel_at_origin (M:Model):
    firstIR M (0,0,0)= -(1/M.γ^2) ∧ lastIR M (0,0,0)=0:=by
  simp only [firstIR,lastIR,sinc_zero,cos_zero,sin_zero,one_mul,zero_mul,add_zero,and_true]
  unfold lorentz A;field_simp [M.γ_pos.ne'];ring

theorem triad_linear {M:Model} {l:Filter ℝ} {x y z V:ℝ→ℝ} {X Y Z:ℝ}
    (hx:Tendsto x l (𝓝 0)) (hy:Tendsto y l (𝓝 0)) (hz:Tendsto z l (𝓝 0))
    (hX:Tendsto (fun t=>V t*x t) l (𝓝 (M.lam*X)))
    (hY:Tendsto (fun t=>V t*y t) l (𝓝 (M.lam*Y)))
    (hZ:Tendsto (fun t=>V t*z t) l (𝓝 (M.lam*Z))):
    Tendsto (fun t=>V t*logTriadRate M (x t) (y t) (z t)) l (𝓝 ((Y+Z)/M.γ)):=by
  have hf:Continuous (firstIR M):=by unfold firstIR;fun_prop
  have hg:Continuous (lastIR M):=by unfold lastIR;fun_prop
  have h1:=(hf.tendsto ((0,0,0):Phase3)).comp (hx.prodMk_nhds (hy.prodMk_nhds hz))
  have h2:=(hg.tendsto ((0,0,0):Phase3)).comp (hy.prodMk_nhds (hz.prodMk_nhds hx))
  have h3:=(hf.tendsto ((0,0,0):Phase3)).comp (hx.prodMk_nhds (hz.prodMk_nhds hy))
  have hh:=(((hY.mul h1).add (hX.mul h2)).add (hZ.mul h3)).const_mul (-M.γ/M.lam)
  rw [(kernel_at_origin M).1,(kernel_at_origin M).2] at hh
  convert hh using 1
  · funext t;unfold logTriadRate;rw [grad_factor];dsimp only [Function.comp_def,Pi.mul_apply,Pi.add_apply];ring
  · congr 1;field_simp [M.γ_pos.ne',M.lam_pos.ne'];ring

theorem incoming_directional_rates {M:Model} {p:ℝ} (hp:p≠0) (u z:ℝ→Vec)
    (h:∀t,CanonicalAt M (energy p) u z t) (s:ℝ)
    (hn:∀t,phaseMean M (u t) (z t)≤0) (hb:∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atBot (𝓝 0))
    (i:Fin 3):
    Tendsto (fun t=>chartVolume (u t)*phaseH M (u t) (z t) i) atBot
       (𝓝 (irCharge M p (z s) i/M.γ)):=by
  let V:=fun t=>chartVolume (u t)
  let x:=fun i t=>phaseTrip M (u t) (z t) i
  let Z:=irCharge M p (z s)
  have hB:=incoming_mean_limit hp u z h s hn hb
  have hx (i:Fin 3):Tendsto (fun t=>V t*x i t) atBot (𝓝 (M.lam*Z i)):=by
    have hh:=hB.add_const (M.lam*(z s i-center (z s)))
    rw [show -(M.lam*incomingMean M p (z s))+M.lam*(z s i-center (z s))=M.lam*Z i by
      unfold Z irCharge;ring] at hh
    exact hh.congr (fun t=>(scaled_phase_center M u z h s t i).symm)
  have hT (i j k:Fin 3):=triad_linear (hb i) (hb j) (hb k) (hx i) (hx j) (hx k)
  let j:=axisSucc i;let k:=axisSucc j
  have hh:=(((hT j k i).add (hT k i j)).sub (hT i j k)).div_const 2
  convert hh using 1
  · funext t;unfold phaseH hubbleDir;dsimp only [k,j,V,x,Pi.add_apply,Pi.sub_apply];ring
  · congr 1;ring

theorem incoming_volume_velocity {M:Model} {p:ℝ} (hp:p≠0) (u z:ℝ→Vec)
    (h:∀t,CanonicalAt M (energy p) u z t) (s:ℝ) (hn:∀t,phaseMean M (u t) (z t)≤0)
    (hb:∀i,Tendsto (fun t=>phaseTrip M (u t) (z t) i) atBot (𝓝 0)):
    Tendsto (fun t=>deriv (fun r=>chartVolume (u r)) t) atBot (𝓝 (-(3*incomingMean M p (z s)/M.γ))):=by
  have hh:=incoming_directional_rates hp u z h s hn hb
  have hs:=((hh 0).add (hh 1)).add (hh 2)
  convert hs using 1
  · funext t
    rw [(volume_along (h t).u0 (h t).u1 (h t).u2).deriv]
    change chartVolume (u t)*logVRate M (u t) (z t)=_
    rw [←phase_sum]
    ring
  · congr 1;unfold irCharge HamiltonFlow.center;ring

end
end LQG.Phenomenology.CanonicalLife

#print axioms LQG.Phenomenology.CanonicalLife.incoming_volume_velocity
