import LQG.SpinFoam.ResolvedAffineChain
import LQG.SpinFoam.MultiplicativeWeightedIBP

/-! An actual directional derivative of the singular angular current
with its CP¹ density. The equality keeps the original normalized
unbounded density on *both* sides; after factoring it out only a
globally smooth weighted divergence is left. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix
open scoped ContDiff
noncomputable section
def radius(x:V):ℝ:=len x 0*len x 1
def rho(x:V):ℝ:=(radius x)⁻¹^2
def current(U F:V→ℂ)(x:V):ℂ:=(((radius x)⁻¹:ℝ):ℂ)*(U x*F x)
theorem curve_function(M N:Mat2){z:Spinor}(w:Spinor)(ma:pull M z≠(0,0))(nb:pull N z≠(0,0))
    {G:V→ℂ}(d:ContDiff ℝ ∞ G):
    HasDerivAt (fun v=>G (draw M N (spinLine z w v)))
      (((radius (draw M N z):ℝ):ℂ)⁻¹*fderiv ℝ G (draw M N z) (step w (draw M N z))) 0:=by
  let x:=draw M N z;let r:=radius x
  have rp:0<r:=mul_pos (mag_pos ma) (mag_pos nb)
  have ev:draw M N (spinLine z w (r*0))=x:=by simp [x,spinLine_zero]
  have base:=lift_curve M N z w ma nb
  change HasDerivAt (fun v=>draw M N (spinLine z w (r*v))) (step w x) 0 at base
  have dg:HasFDerivAt G (fderiv ℝ G x) ((fun v=>draw M N (spinLine z w (r*v))) 0):=by dsimp only;rw [ev];exact (d.differentiable (by simp) x).hasFDerivAt
  have ge:=dg.comp_hasDerivAt 0 base
  have f:HasDerivAt (fun v:ℝ=>r⁻¹*v) r⁻¹ 0:=by simpa using (hasDerivAt_id' (0:ℝ)).const_mul r⁻¹
  have hg:HasDerivAt (G ∘ (fun v=>draw M N (spinLine z w (r*v)))) (fderiv ℝ G x (step w x)) (r⁻¹*0):=by simpa using ge
  have g:=hg.scomp 0 f
  simpa [Function.comp_def,←mul_assoc,rp.ne',Complex.real_smul,x,r] using g
theorem length_direction(M:Mat2){z:Spinor}(w:Spinor)(nz:pull M z≠(0,0)):
    HasDerivAt (fun v=>mag (pull M (spinLine z w v))) (herm (unitRay (pull M z)) (pull M w)).re 0:=by
  have h:=mag_derivative (unitRay_norm nz) (mag_pos nz) (pull M w)
  rw [scale_mag nz] at h;simpa only [pull_line] using h
theorem current_derivative(M N:Mat2){z:Spinor}(w:Spinor)(ma:pull M z≠(0,0))(nb:pull N z≠(0,0))
    {U F:V→ℂ}(su:ContDiff ℝ ∞ U)(sf:ContDiff ℝ ∞ F):
    HasDerivAt (fun v=>current U F (draw M N (spinLine z w v)))
      ((rho (draw M N z):ℂ)*adjoint w U F (draw M N z)) 0:=by
  let x:=draw M N z
  let s:=mag (pull M z);let t:=mag (pull N z)
  let ds:=(herm (unitRay (pull M z)) (pull M w)).re
  let dt:=(herm (unitRay (pull N z)) (pull N w)).re
  have hs:=length_direction M w ma;have ht:=length_direction N w nb
  have der:= (hs.mul ht)
  have sp:0<s:=mag_pos ma;have tp:0<t:=mag_pos nb
  have R:(s:ℂ)*t≠0:=mul_ne_zero (ofReal_ne_zero.mpr sp.ne') (ofReal_ne_zero.mpr tp.ne')
  have neq:mag (pull M (spinLine z w 0))*mag (pull N (spinLine z w 0))≠0:=by rw [spinLine_zero];exact mul_ne_zero sp.ne' tp.ne'
  have inv:HasDerivAt (fun v=>((mag (pull M (spinLine z w v))*mag (pull N (spinLine z w v)))⁻¹:ℝ))
        (-(ds*t+s*dt)/(s*t)^2) 0:=by simpa only [Pi.mul_apply,Pi.inv_apply,spinLine_zero,s,t,ds,dt] using! der.inv neq
  have fd:=curve_function M N w ma nb (su.mul sf)
  have prod:=inv.ofReal_comp.mul fd
  apply prod.congr_deriv
  simp only [spinLine_zero]
  change (↑(-(ds*t+s*dt)/(s*t)^2):ℂ)*(U x*F x)+((↑((s*t)⁻¹):ℂ))*
      ((↑(s*t):ℂ)⁻¹*(fderiv ℝ (fun y=>U y*F y) x) (step w x)) =
     (↑((s*t)⁻¹^2):ℂ)*((fderiv ℝ (fun y=>U y*F y) x) (step w x)+(↑(-(t*ds+s*dt)):ℂ)*(U x*F x))
  push_cast
  field_simp [R,ofReal_ne_zero.mpr sp.ne',ofReal_ne_zero.mpr tp.ne'] <;>ring
#print axioms current_derivative
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
