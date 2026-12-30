import LQG.SpinFoam.ResolvedPhysicalDrawing
import LQG.SpinFoam.ResolvedKernelDerivative

/-! Reattach the regular first-jet symbol to the *original unscaled
frames* in the Lorentzian coherent integrand. Independent positive frame
normalizations do not change a logarithmic derivative; both normalized
length factors survive and are bounded above by two. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix
open scoped ComplexConjugate
noncomputable section
theorem clear_scaling(n:ℕ)(p s t A B:ℝ)(a0:A≠0)(b0:B≠0)(v w l r h k:ℂ):
    cleared n p (s/A) (t/B) (v/A) (w/B) (l/A) (r/B) h k=cleared n p s t v w l r h k / ((A:ℂ)*B):=by
  unfold cleared;simp only [ofReal_div,div_ofReal_re]
  have aa:(A:ℂ)≠0:=ofReal_ne_zero.mpr a0;have bb:(B:ℂ)≠0:=ofReal_ne_zero.mpr b0
  push_cast;field_simp

def trueSymbol(n:ℕ)(p:ℝ)(X Y:Frame)(z ξ χ w:Spinor):ℂ:=
  symbol n p (rlen X z) (rlen Y z) (N X) (N Y) (unitRay (transport X z)) (unitRay (transport Y z)) ξ χ w
def physicalQ(X Y:Frame)(z ξ χ:Spinor):ℂ:=crossQ (unitRay (transport X z)) (unitRay (transport Y z)) ξ χ
theorem bridge {z:Spinor}(nz:z≠(0,0))(n:ℕ)(p:ℝ)(X Y:Frame)(ξ η w:Spinor):
    (rlen X z:ℂ)*rlen Y z*deriv (directionalWedge (n+1) p X Y z w ξ η) 0=
    phase p (transport X z) (transport Y z)*(physicalQ X Y z ξ (antipode η))^n*trueSymbol (n+1) p X Y z ξ (antipode η) w:=by
  let a:=unitRay (transport X z);let b:=unitRay (transport Y z)
  let s:=mag (transport X z);let t:=mag (transport Y z)
  let A:=‖entries X‖;let B:=‖entries Y‖
  let α:=transport X w;let β:=transport Y w
  let χ:=antipode η
  have ua:=unitRay_norm (transport_ne_zero X nz);have ub:=unitRay_norm (transport_ne_zero Y nz)
  have sp:=mag_pos (transport_ne_zero X nz);have tp:=mag_pos (transport_ne_zero Y nz)
  have hx:=scale_mag (transport_ne_zero X nz);have hy:=scale_mag (transport_ne_zero Y nz)
  have aa:A≠0:=norm_ne_zero_iff.mpr (entries_nz X);have bb:B≠0:=norm_ne_zero_iff.mpr (entries_nz Y)
  have exactJet:=actual_cleared (ξ:=ξ) (η:=η) ua ub sp tp α β n p
  rw [hx,hy] at exactJet
  have realK:directionalWedge (n+1) p X Y z w ξ η=fun u=>coherentKernel (n+1) p (spinLine (transport X z) α u) (spinLine (transport Y z) β u) ξ η:=by funext u;unfold directionalWedge;rw [transport_spinLine,transport_spinLine]
  rw [realK]
  let V:=herm a α;let W:=herm b β;let L:=herm α ξ;let K:=herm χ β;let H:=herm a ξ;let J:=herm χ b
  have sh:trueSymbol (n+1) p X Y z ξ χ w=cleared (n+1) p s t V W L K H J/((A:ℂ)*B):=by
    rw [←clear_scaling _ _ _ _ _ _ aa bb]
    unfold trueSymbol symbol
    rw [pull_N,pull_N]
    simp only [herm_scale_left,herm_scale_right,map_inv₀,conj_ofReal]
    dsimp only [V,W,L,K,H,J,a,b,α,β,A,B,s,t,rlen]
    simp [div_eq_inv_mul]
  rw [sh]
  change ((s/A:ℝ):ℂ)*((t/B:ℝ):ℂ)*_=phase _ _ _*(H*J)^n*_
  change (s:ℂ)*t*_=phase _ _ _*(H*J)^n*cleared (n+1) p s t V W L K H J at exactJet
  push_cast
  have aa':(A:ℂ)≠0:=ofReal_ne_zero.mpr aa;have bb':(B:ℂ)≠0:=ofReal_ne_zero.mpr bb
  field_simp;linear_combination exactJet
#print axioms bridge
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
