import LQG.Canonical.MilneConnection
import LQG.Canonical.SamuelEmbedding
/-! Minkowski reconstruction, not an assumed intrinsic solution.
The map (τ,u,y,z)↦τ n(u,y,z) covers the entire interior future cone;
curves in this chart give real Minkowski tangents with the Milne
line element −dτ²+(τ/u)²(du²+dy²+dz²). -/
namespace LQG.Canonical.Milne
noncomputable section
open Matrix LQG.Canonical.Cartan4
def light (U W Y Z:ℝ):V:=![(U+W)/2,(U-W)/2,Y,Z]
theorem light_pair (a b c d v w y z:ℝ):
    eta (light a b c d) (light v w y z)= -(a*w+b*v)/2+c*y+d*z:=by
  simp [eta,light];ring
def n (p:V3):V:=light (1/p 0) (p 0+(p 1^2+p 2^2)/p 0) (p 1/p 0) (p 2/p 0)
def X (τ:ℝ) (p:V3):V:=τ •n p
def dn (p h:V3):V:=light (-(h 0)/(p 0)^2)
  (h 0+((2*p 1*h 1+2*p 2*h 2)*p 0-(p 1^2+p 2^2)*h 0)/(p 0)^2)
  ((h 1*p 0-p 1*h 0)/(p 0)^2) ((h 2*p 0-p 2*h 0)/(p 0)^2)
theorem n_curve {p:ℝ→V3} {t:ℝ} {h:V3} (hp:HasDerivAt p h t) (hu:p t 0≠0):
    HasDerivAt (fun s=>n (p s)) (dn (p t) h) t:=by
  have u:=hasDerivAt_pi.mp hp 0;have y:=hasDerivAt_pi.mp hp 1;have z:=hasDerivAt_pi.mp hp 2
  have A:=((hasDerivAt_const t (1:ℝ)).div u hu)
  have B:=u.fun_add (((y.fun_pow 2).fun_add (z.fun_pow 2)).fun_div u hu)
  have C:=y.fun_div u hu;have D:=z.fun_div u hu
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · convert ((A.fun_add B).div_const 2) using 1 <;> simp [n,dn,light] <;> ring
  · convert ((A.fun_sub B).div_const 2) using 1 <;> simp [n,dn,light] <;> ring
  · exact C
  · exact D
theorem n_pair (p:V3) (hp:p 0≠0):eta (n p) (n p)= -1:=by
  rw [n,light_pair];field_simp;ring
theorem n_perp (p h:V3) (hp:p 0≠0):eta (n p) (dn p h)=0:=by
  rw [n,dn,light_pair];field_simp;ring
theorem dn_pair (p h k:V3) (hp:p 0≠0):
    eta (dn p h) (dn p k)=(h ⬝ᵥ k)/(p 0)^2:=by
  rw [dn,dn,light_pair];simp only [dotProduct,Fin.sum_univ_three];field_simp;ring
theorem lapse_shift_curve {τ:ℝ→ℝ} {p:ℝ→V3} {t s:ℝ} {h:V3} (hτ:HasDerivAt τ s t)
    (hp:HasDerivAt p h t) (hu:p t 0≠0):
    HasDerivAt (fun z=>X (τ z) (p z)) (s •n (p t)+τ t •dn (p t) h) t:=by
  apply hasDerivAt_pi.mpr;intro i
  simpa only [X,Pi.smul_apply,smul_eq_mul,Pi.add_apply,add_comm] using hτ.fun_mul (hasDerivAt_pi.mp (n_curve hp hu) i)
theorem metric (τ r s:ℝ) (p h k:V3) (hp:p 0≠0):
    eta (r •n p+τ •dn p h) (s •n p+τ •dn p k)= -r*s+(τ/(p 0))^2*(h ⬝ᵥ k):=by
  simp only [eta_add_l,eta_add_r,Samuel.eta_smul_l,Samuel.eta_smul_r,n_pair p hp,n_perp p k hp,
    eta_symm (dn p h) (n p),n_perp p h hp,dn_pair p h k hp];ring
theorem level (τ:ℝ) (p:V3) (hp:p 0≠0):eta (X τ p) (X τ p)= -τ^2:=by
  simp [X,Samuel.eta_smul_l,Samuel.eta_smul_r,n_pair p hp];ring
theorem reconstruct (v:V) {τ:ℝ} (hr:τ^2= -eta v v) (ht:τ≠0) (hu:v 0+v 1≠0):
    X τ ![τ/(v 0+v 1),v 2/(v 0+v 1),v 3/(v 0+v 1)]=v:=by
  have h:=hr;unfold eta at h;funext i;fin_cases i <;> simp [X,n,light] <;> field_simp [ht,hu] <;> nlinarith
#print axioms lapse_shift_curve
#print axioms metric
#print axioms reconstruct
end
end LQG.Canonical.Milne
