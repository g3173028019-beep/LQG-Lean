import LQG.Canonical.ADMConformalChart
namespace LQG.Canonical.ADMVariation.Shifts
noncomputable section
open Vendor.Lightlike
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
def ringOfCharts : Subring (V3→ℝ) where
 carrier:={f | ContDiff ℝ ∞ f}
 zero_mem':=by change ContDiff ℝ ∞ (fun _:V3=>0);exact contDiff_const
 one_mem':=by change ContDiff ℝ ∞ (fun _:V3=>1);exact contDiff_const
 add_mem':=by intro f g hf hg; change ContDiff ℝ ∞ (fun x=>f x+g x); exact (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
 neg_mem':=by intro f hf; change ContDiff ℝ ∞ (fun x=> -f x); exact (show ContDiff ℝ ∞ f from hf).neg
 mul_mem':=by intro f g hf hg; change ContDiff ℝ ∞ (fun x=>f x*g x); exact (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
abbrev R:=↥ringOfCharts
abbrev VF:=Coord→R
abbrev TF:=Coord→Coord→R
def ev (f:R)(x:V3):ℝ:=f.1 x
def K (r:ℝ):R:=⟨fun _=>r,by change ContDiff ℝ ∞ (fun _:V3=>r);exact contDiff_const⟩
theorem smooth (f:R):ContDiff ℝ ∞ f.1:=by exact (show ContDiff ℝ ∞ f.1 from f.property)
theorem df (f:R)(x:V3):DifferentiableAt ℝ f.1 x:=(smooth f).differentiable (by simp) x
@[simp] theorem ev_add (f g:R)(x:V3):ev (f+g) x=ev f x+ev g x:=rfl
@[simp] theorem ev_sub (f g:R)(x:V3):ev (f-g) x=ev f x-ev g x:=rfl
@[simp] theorem ev_mul (f g:R)(x:V3):ev (f*g) x=ev f x*ev g x:=rfl
@[simp] theorem ev_const (z:ℝ)(x:V3):ev (K z) x=z:=rfl
def D (i:Coord)(f:R):R:=⟨pd i f.1,by change ContDiff ℝ ∞ (fun x=>fderiv ℝ f.1 x (Pi.single i 1));exact ((smooth f).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const⟩
theorem D_add (i:Coord)(f g:R):D i (f+g)=D i f+D i g:=by
 apply Subtype.ext;funext x
 change fderiv ℝ (fun y=>f.1 y+g.1 y) x _=_
 rw [fderiv_fun_add (df f x) (df g x)];rfl
theorem D_sub (i:Coord)(f g:R):D i (f-g)=D i f-D i g:=by
 apply Subtype.ext;funext x
 change fderiv ℝ (fun y=>f.1 y-g.1 y) x _=_
 rw [fderiv_fun_sub (df f x) (df g x)];rfl
theorem D_mul (i:Coord)(f g:R):D i (f*g)=f*D i g+g*D i f:=by
 apply Subtype.ext;funext x;exact Conformal.pd_mul i (df f x) (df g x)
theorem D_K (i:Coord)(r:ℝ):D i (K r)=0:=by
 apply Subtype.ext;funext x;exact pd_const i r x
theorem D_comm (a b:Coord)(f:R):D a (D b f)=D b (D a f):=by
 apply Subtype.ext;funext x
 have sd:Differentiable ℝ (fderiv ℝ f.1):=((smooth f).fderiv_right (m:=1) (by simp)).differentiable (by norm_num)
 have h (i j:Coord):pd i (pd j f.1) x=fderiv ℝ (fderiv ℝ f.1) x (Pi.single i 1) (Pi.single j 1):=by
   unfold pd;rw [fderiv_clm_apply (sd x) (differentiableAt_const (Pi.single j 1))];simp
 change pd a (pd b f.1) x=pd b (pd a f.1) x
 rw [h,h];exact (smooth f).contDiffAt.isSymmSndFDerivAt (x:=x) (by simp) _ _
#print axioms D_comm
end
end LQG.Canonical.ADMVariation.Shifts
