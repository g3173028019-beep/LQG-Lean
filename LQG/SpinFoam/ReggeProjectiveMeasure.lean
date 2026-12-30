import LQG.SpinFoam.CoherentHomogeneity
import LQG.SpinFoam.CriticalWedgeAtlas

/-! Exact CP¹ Jacobian of a different spinor chart at every face. Using X†z,
Y†z rather than normalized representatives retains both projective densities.
The Möbius determinant cancels their homogeneity. The double norm is strictly
positive even away from the geometric saddle. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix MeasureTheory LightlikePort
open scoped ENNReal
noncomputable section
def invFaceDensity(X Y:Frame)(z:Spinor):ℝ:=(sizeSq (transport X z)*sizeSq (transport Y z))⁻¹
theorem invFace_pos(X Y:Frame){z:Spinor}(h:z≠(0,0)):(0:ℝ) < invFaceDensity X Y z:=
  inv_pos.mpr (mul_pos (sizeSq_pos (transport_ne_zero _ h)) (sizeSq_pos (transport_ne_zero _ h)))
theorem invFace_homogeneous(X Y:Frame)(z:Spinor)(c:ℂ):
    invFaceDensity X Y (scale c z)=(‖c‖^4)⁻¹*invFaceDensity X Y z:=by
  unfold invFaceDensity;rw [transport_scale,transport_scale,sizeSq_scale,sizeSq_scale,normSq_eq_norm_sq]
  rw [←mul_inv];congr 1;ring
theorem denom_chart_ae(P X Y:Frame):
    (fun u=>invFaceDensity X Y (transport P (chart u)))=ᵐ[volume]
      fun u=>(‖den (mirrorFrame P) u‖^4)⁻¹ *invFaceDensity X Y (chart (mob (mirrorFrame P) u)):=by
  filter_upwards [ae_den_ne_zero (mirrorFrame P)] with u hu
  rw [transported_chart_decomposition _ _ hu,invFace_homogeneous]
theorem cp1_change(P X Y:Frame)(F:ℂ→ℝ≥0∞):
    (∫⁻u,ENNReal.ofReal (invFaceDensity X Y (chart u))*F u)=
      ∫⁻u,ENNReal.ofReal (invFaceDensity X Y (transport P (chart u)))*F (mob (mirrorFrame P) u):=by
  rw [lintegral_mob (mirrorFrame P) (fun u=>ENNReal.ofReal (invFaceDensity X Y (chart u))*F u)]
  apply lintegral_congr_ae;filter_upwards [denom_chart_ae P X Y] with u h
  rw [h,ENNReal.ofReal_mul (by positivity),mul_assoc]
namespace CriticalConfiguration
variable (S:CriticalConfiguration)
def movingFrame (i:Tet)(q:LieDomain):Frame:=(frame 1 one_ne_zero (readTriple (node q i)) 1)*S.D.frame i
theorem moving_adjoint(i:Tet)(q:LieDomain):(S.movingFrame i q).valᴴ=S.M i q:=by
  change (((raw 1 (readTriple (node q i)) 1)ᴴ * (S.D.frame i).val):Mat2)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_conjTranspose];rfl
theorem true_spins(e:Face)(q:LieDomain):
   S.ends e q=(transport (S.movingFrame e.1.1 q) (S.ray e q),transport (S.movingFrame e.1.2 q) (S.ray e q)):=by
  simp only [ends,←S.moving_adjoint,adj_action]
theorem ray_coordinate(e:Face)(q:LieDomain):S.ray e q=transport (S.atlas e).P⁻¹ (chart (q.2 e)):=by simp [ray,cutRay,sharedRay,chart]
theorem true_ray_ne(e:Face)(q:LieDomain):S.ray e q≠(0,0):=by rw [S.ray_coordinate];exact transport_ne_zero _ (chart_ne _)
def faceVolume(e:Face)(q:LieDomain):ℝ:=(sizeSq (S.ends e q).1*sizeSq (S.ends e q).2)⁻¹
theorem faceVolume_eq(e:Face)(q:LieDomain):S.faceVolume e q=invFaceDensity (S.movingFrame e.1.1 q) (S.movingFrame e.1.2 q) (S.ray e q):=by rw [faceVolume,S.true_spins];rfl
private theorem position_nonzero (a:Ends)(X Y:Frame)(z:Spinor)(hn:z≠(0,0))
    (eq:a=(transport X z,transport Y z)):0<sizeSq a.1*sizeSq a.2:=by
  rw [eq];exact mul_pos (sizeSq_pos (transport_ne_zero X hn)) (sizeSq_pos (transport_ne_zero Y hn))
attribute [local irreducible] ray ends movingFrame
theorem area_den_positive(e:Face)(q:LieDomain):0<sizeSq (S.ends e q).1*sizeSq (S.ends e q).2:=
  position_nonzero (S.ends e q) (S.movingFrame e.1.1 q) (S.movingFrame e.1.2 q) (S.ray e q) (S.true_ray_ne e q) (S.true_spins e q)
theorem faceVolume_pos(e:Face)(q:LieDomain):0<S.faceVolume e q:=by
  change (0:ℝ)<(sizeSq (S.ends e q).1*sizeSq (S.ends e q).2)⁻¹
  rw [inv_pos];exact S.area_den_positive e q
theorem faceVolume_cont(e:Face):Continuous (S.faceVolume e):=by
  have A:= (S.ends_smooth e).continuous
  have S0:Continuous sizeSq:=by unfold sizeSq;fun_prop
  apply Continuous.inv₀ ((S0.comp A.fst).mul (S0.comp A.snd))
  intro q;change sizeSq (S.ends e q).1*sizeSq (S.ends e q).2≠0
  have P := S.area_den_positive e q
  exact ne_of_gt P
end CriticalConfiguration
#print axioms cp1_change
#print axioms CriticalConfiguration.faceVolume_pos
end
end LQG.SpinFoam.GroupHessian
