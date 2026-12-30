import LQG.Kinematics.KSFiniteSurfaceRotor
import LQG.Kinematics.AnalyticMeshRealThreeManifolds
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
/-! Pinned Mathlib. The charge is the integral of the actual real
densitized triad through a coordinate square of area h², not an
opaque map on labels. Cyclic coordinate choices fix the orientation. -/
noncomputable section
namespace LQG.Kinematics.KS.Spatial
open MeasureTheory Set Filter
open scoped Topology unitInterval
open LQG.Kinematics.AnalyticMesh.ManifoldReal (Three)
abbrev UV:=I×I
/-- First index is the spatial density component, second is internal colour. -/
abbrev Field:=Axis→Axis→C(Three,ℝ)
def patch (a:Axis)(p:Three)(h:ℝ)(uv:UV):Three:=match a with
 | .x=>(p.1,p.2.1+h*(uv.1:ℝ),p.2.2+h*(uv.2:ℝ))
 | .y=>(p.1+h*(uv.2:ℝ),p.2.1,p.2.2+h*(uv.1:ℝ))
 | .z=>(p.1+h*(uv.1:ℝ),p.2.1+h*(uv.2:ℝ),p.2.2)
theorem patch_cont (a:Axis)(p:Three):Continuous (fun z:ℝ×UV=>patch a p z.1 z.2):=by
 cases a <;> dsimp [patch] <;> fun_prop
@[simp] theorem patch_zero (a:Axis)(p:Three)(uv:UV):patch a p 0 uv=p:=by cases a <;> simp [patch]
def avg (b:Field)(a i:Axis)(p:Three)(h:ℝ):ℝ:=∫uv:UV,b a i (patch a p h uv)
def flux (b:Field)(a i:Axis)(p:Three)(h:ℝ):ℝ:=h^2*avg b a i p h
theorem avg_cont (b:Field)(a i:Axis)(p:Three):Continuous (avg b a i p):=by
 let f:ℝ→UV→ℝ:=fun h uv=>b a i (patch a p h uv)
 have hf:Continuous f.uncurry:=(b a i).continuous.comp (patch_cont _ _)
 have q:=continuous_parametric_integral_of_continuous (μ:=(volume:Measure UV)) (f:=f) hf
   (s:=(univ:Set UV)) isCompact_univ
 simpa [avg,f] using q
@[simp] theorem avg_zero (b:Field)(a i:Axis)(p:Three):avg b a i p 0=b a i p:=by
 simp [avg]
theorem flux_cont (b:Field)(a i:Axis)(p:Three):Continuous (flux b a i p):=
 (continuous_id.pow 2).mul (avg_cont b a i p)
@[simp] theorem flux_zero (b:Field)(a i:Axis)(p:Three):flux b a i p 0=0:=by simp [flux]
theorem measured_density (b:Field)(a i:Axis)(p:Three):
 Tendsto (fun h=>flux b a i p h/h^2) (𝓝[>] (0:ℝ)) (𝓝 (b a i p)):=by
 have c:Tendsto (avg b a i p) (𝓝[>] (0:ℝ)) (𝓝 (b a i p)):=by
   simpa using (avg_cont b a i p).continuousAt.continuousWithinAt (s:=Ioi 0)
 refine c.congr' ?_
 filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with h hh
 have nz:h≠0:=ne_of_gt hh
 simp [flux,nz]
theorem detectable (b c:Field){a i:Axis}{p:Three}(hc:b a i p≠c a i p):
 ∀ᶠ h in 𝓝[>] (0:ℝ),0<|flux b a i p h-flux c a i p h| ∧ |flux b a i p h-flux c a i p h|<1/4:=by
 have H:Tendsto (fun h=>avg b a i p h-avg c a i p h) (𝓝[>] 0) (𝓝 (b a i p-c a i p)):=by
   simpa using ((avg_cont b a i p).sub (avg_cont c a i p)).continuousAt.continuousWithinAt (s:=Ioi 0)
 have J:Tendsto (fun h=>|flux b a i p h-flux c a i p h|) (𝓝[>] 0) (𝓝 (0:ℝ)):=by
   simpa using (((flux_cont b a i p).sub (flux_cont c a i p)).abs).continuousAt.continuousWithinAt (s:=Ioi 0)
 have nonzero:=H (isOpen_ne.mem_nhds (sub_ne_zero.mpr hc))
 have small:=J (Iio_mem_nhds (show (0:ℝ)<1/4 by norm_num))
 filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)),nonzero,small] with h pos ne lt
 refine ⟨abs_pos.mpr ?_,lt⟩
 unfold flux;rw [←mul_sub];exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt pos)) ne
theorem small_rectangle {b c:Field}(ne:b≠c){radius:ℝ}(rr:0<radius):
 ∃(a i:Axis)(p:Three)(h:ℝ),0<h ∧ h<radius ∧ 0<|flux b a i p h-flux c a i p h| ∧
 |flux b a i p h-flux c a i p h|<1/4:=by
 have diff:∃ a i p,b a i p≠c a i p:=by
   by_contra! same
   apply ne;funext a i;ext p;exact same a i p
 obtain ⟨a,i,p,d⟩:=diff
 obtain ⟨h,r,test⟩:=((show ∀ᶠ h:ℝ in 𝓝[>] 0,h∈Ioo 0 radius from Ioo_mem_nhdsGT rr).and (detectable b c d)).exists
 exact ⟨a,i,p,h,r.1,r.2,test⟩
#print axioms measured_density
#print axioms small_rectangle
end LQG.Kinematics.KS.Spatial
