import LQG.Canonical.AOSHybridPair
namespace LQG.Canonical.AOS.Hybrid
noncomputable section
open Real
def regJ (W V U U1 S S1 G : ℝ→ℝ) (x:ℝ) :=
 (V x*(S x+W x*S1 x)-2*W x*S x*U1 x/U x)/(U x*G x)
def Z (e q k:ℝ) := regJ (w e) (w1 e) (u q) (u1 q)
  (fun x=>sumF k (w e x)) (fun x=>sum1 k (w e x)) (fun x=>gapF k (w e x))
private theorem genericJet {W V U U1 S S1 G:ℝ→ℝ} {h v t s ds d dd:ℝ}
 (hw:HasDerivAt W 1 0) (hV:HasDerivAt V h 0) (hU:HasDerivAt U t 0)
 (hdU:DifferentiableAt ℝ U1 0) (hS:HasDerivAt S ds 0) (hdS:DifferentiableAt ℝ S1 0)
 (hG:HasDerivAt G dd 0) (wz:W 0=0) (vz:V 0=1) (uz:U 0=v) (duz:U1 0=t)
 (sz:S 0=s) (dsz:S1 0=ds) (gz:G 0=d) (hn:v≠0) (dn:d≠0) :
 HasDerivAt (regJ W V U U1 S S1 G)
  (((h*s+2*ds-2*s*t/v)*(v*d)-s*(t*d+v*dd))/(v*d)^2) 0 := by
  have A:=hV.fun_mul (hS.fun_add (hw.fun_mul hdS.hasDerivAt))
  have B:=((((hw.const_mul 2).fun_mul hS).fun_mul hdU.hasDerivAt).fun_div hU (by rwa [uz]))
  have C:=(A.fun_sub B).fun_div (hU.fun_mul hG) (by dsimp;rw [uz,gz];exact mul_ne_zero hn dn)
  convert C using 1 <;> (try rfl) <;> (try simp [regJ,wz,vz,uz,duz,sz,dsz,gz]) <;> field_simp [hn,dn] <;> ring
theorem jet_defect {e q k:ℝ} (he:0≤e) (hq:0≤q) (hk:0<k) :
 u q 0*deriv (Z e q k) 0-gapF k 0 =
   k*(k+2)*((e+e^2/2)*(1+q)+12*q)/(3*(1+q)) := by
 have ne : 1+e≠0 := by positivity
 obtain ⟨wz,vz,hz,uz,dz⟩ := horizon e q ne
 have un : 1+q≠0 := by positivity
 have kn : k+3≠0 := by positivity
 have denz : 0<den k (w e 0) := by rw [wz];unfold den;positivity
 obtain ⟨g0,g1,s0,s1⟩ := gap_horizon hk
 have gp : 0<gapF k 0 := by rw [g0];positivity
 have W : HasDerivAt (w e) 1 0 := by simpa only [vz] using w_slope e 0 ne
 have V : HasDerivAt (w1 e) (1+e+e^2/2) 0 := by simpa only [hz] using w1_slope e 0 ne
 have U : HasDerivAt (u q) (2*(1-q)) 0 := by simpa only [dz] using u_slope q 0
 have S : HasDerivAt (fun x=>sumF k (w e x)) (sum1 k 0) 0 := by
   simpa [wz] using! (sum_slope k (w e 0) denz.ne').comp 0 W
 have G : HasDerivAt (fun x=>gapF k (w e x)) (gap1 k 0) 0 := by
   simpa [wz] using! (gap_slope k (w e 0) denz.ne').comp 0 W
 have DU : DifferentiableAt ℝ (u1 q) 0 := by unfold u1;fun_prop
 have D1 : DifferentiableAt ℝ (sum1 k) (w e 0) := by
   unfold sum1 gap1;have hN:DifferentiableAt ℝ (num k) (w e 0) := by unfold num;fun_prop
   have hD:DifferentiableAt ℝ (den k) (w e 0) := by unfold den;fun_prop
   fun_prop (disch:=positivity)
 have DS : DifferentiableAt ℝ (fun x=>sum1 k (w e x)) 0 := D1.comp 0 W.differentiableAt
 have J := genericJet (s:=sumF k 0) (ds:=sum1 k 0) (d:=gapF k 0) W V U DU S DS G wz vz uz dz (by simp only [wz]) (by simp only [wz]) (by simp only [wz]) un gp.ne'
 change u q 0*deriv (regJ _ _ _ _ _ _ _) 0-gapF k 0=_
 rw [J.deriv,uz,s0,s1,g0,g1];field_simp [un,kn] <;> ring
#print axioms jet_defect
end
end LQG.Canonical.AOS.Hybrid
