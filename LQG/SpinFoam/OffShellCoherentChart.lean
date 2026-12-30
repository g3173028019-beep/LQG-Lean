import LQG.SpinFoam.SmoothReggeKernel
import LQG.SpinFoam.ReggePhysicalDensity
import LQG.SpinFoam.NoncompactRealSaturation

/-! Full 44-real-dimensional chart at an arbitrary EPRL coherent
configuration. Angular stationarity and geometric shape matching are NOT
required. Source and target share the same projective ray, and all four
free integration nodes are genuine SL₂(C) frames. -/
namespace LQG.SpinFoam.GroupHessian.OffShell
open Complex Matrix Finset Set Metric Laplace
open scoped ContDiff Topology BigOperators
noncomputable section
variable (D:VertexDatum)
def F(i:Tet)(q:LieDomain):Frame:=frame 1 one_ne_zero (readTriple (node q i)) 1 * D.frame i
def P(e:Face):Frame:=unitAxes (unitRay (D.z e)) (unitRay_norm (D.nonzero e))
def ray(e:Face)(q:LieDomain):Spinor:=transport (P D e)⁻¹ (chart (q.2 e))
def endpoint(i:Tet)(e:Face)(q:LieDomain):Spinor:=transport (F D i q) (ray D e q)
theorem actual_frame(i:Tet)(q:LieDomain):F D i q=nodeChart (adjCoords (orderTriple (node q i)))*D.frame i:=by
  apply Subtype.ext
  change (raw 1 (readTriple (node q i)) 1)ᴴ*(D.frame i).val=(nodeChart (adjCoords _)).val*_
  rw [adj_node,nodeChart,triangular_bruhat,orderJet]
theorem form(i:Tet)(e:Face)(q:LieDomain):endpoint D i e q=act ((D.frame i).valᴴ*raw 1 (readTriple (node q i)) 1) (ray D e q):=by
  rw [endpoint,←adj_action];change act (((raw 1 (readTriple (node q i)) 1)ᴴ * (D.frame i).val):Mat2)ᴴ _=_
  rw [conjTranspose_mul,conjTranspose_conjTranspose]
theorem node0(i:Tet):node (0:LieDomain) i=0:=by refine Fin.cases rfl (fun _=>rfl) i
theorem local_identity:frame 1 one_ne_zero (readTriple 0) 1=1:=by
  apply Subtype.ext;change (raw 1 (readTriple 0) 1)ᴴ=1
  ext i j;fin_cases i <;> fin_cases j <;>simp [readTriple,raw,h,hi,conjTranspose_apply]
theorem frame_center(i:Tet):F D i 0=D.frame i:=by rw [F,node0,local_identity,one_mul]
theorem ray_center(e:Face):ray D e 0=unitRay (D.z e):=axis_undo_star _ _
theorem nozero(i:Tet)(e:Face)(q:LieDomain):endpoint D i e q≠(0,0):=
  transport_ne_zero _ (transport_ne_zero _ (chart_ne _))
theorem endpoints_smooth(i:Tet)(e:Face):ContDiff ℝ ∞ (endpoint D i e):=by
  have N:ContDiff ℝ ∞ (fun q:LieDomain=>node q i):=by
    refine Fin.cases contDiff_const (fun j=>?_) i;exact (contDiff_apply ℝ _ j).comp contDiff_fst
  have rawS(a b:Fin 2):ContDiff ℝ ∞ (fun q:Triple=>raw 1 (readTriple q) 1 a b):=by
    fin_cases a <;>fin_cases b <;>simp [raw,readTriple,h,hi] <;>fun_prop
  have M(a b:Fin 2):ContDiff ℝ ∞ (fun q:LieDomain=>((D.frame i).valᴴ*raw 1 (readTriple (node q i)) 1:Mat2) a b):=by
    simpa only [mul_apply] using! (ContDiff.sum (s:=univ) (fun j _=>contDiff_const.mul ((rawS j b).comp N)))
  have R:ContDiff ℝ ∞ (ray D e):=by
    unfold ray transport chart;apply ContDiff.prodMk <;>fun_prop
  rw [funext (form D i e)]
  exact (((M 0 0).mul R.fst).add ((M 0 1).mul R.snd)).prodMk (((M 1 0).mul R.fst).add ((M 1 1).mul R.snd))
def data(q:LieDomain):VertexDatum:={D with frame:=fun i=>F D i q,z:=fun e=>ray D e q,nonzero:=fun e=>transport_ne_zero _ (chart_ne _)}
def ν(q:LieDomain):ℝ:=(∏i:Fin 4,nodeWeight (orderTriple (q.1 i)))*∏e:Face,invFaceDensity (F D e.1.1 q) (F D e.1.2 q) (ray D e q)
attribute [local irreducible] F P ray
theorem density_pos(q:LieDomain):0<ν D q:=by
  have a:0<∏i:Fin 4,nodeWeight (orderTriple (q.1 i)):=prod_pos fun _ _=>Real.exp_pos _
  have z(e:Face):ray D e q≠(0,0):=by unfold ray;exact transport_ne_zero _ (chart_ne _)
  have b(e:Face):0 < invFaceDensity (F D e.1.1 q) (F D e.1.2 q) (ray D e q):=invFace_pos _ _ (z e)
  exact mul_pos a (prod_pos (fun e _=>b e))
theorem size_smooth:ContDiff ℝ ∞ sizeSq:=by
  have N:ContDiff ℝ ∞ Complex.normSq:=(Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (N.comp contDiff_fst).add (N.comp contDiff_snd)
theorem density_smooth:ContDiff ℝ ∞ (ν D):=by
  have group(i:Fin 4):ContDiff ℝ ∞ (fun q:LieDomain=>nodeWeight (orderTriple (q.1 i))):=by
    have z:ContDiff ℝ ∞ (fun q:LieDomain=>(q.1 i).1):=by fun_prop
    exact (contDiff_const.mul (Complex.reCLM.contDiff.comp z)).exp
  have face(e:Face):ContDiff ℝ ∞ (fun q=>invFaceDensity (F D e.1.1 q) (F D e.1.2 q) (ray D e q)):=by
    unfold invFaceDensity; change ContDiff ℝ ∞ (fun q=>(sizeSq (endpoint D e.1.1 e q)*sizeSq (endpoint D e.1.2 e q))⁻¹)
    apply ((size_smooth.comp (endpoints_smooth ..)).mul (size_smooth.comp (endpoints_smooth ..))).inv
    intro q;exact (mul_pos (sizeSq_pos (nozero D e.1.1 e q)) (sizeSq_pos (nozero D e.1.2 e q))).ne'
  exact (contDiff_prod (t:=univ) (fun i _=>group i)).mul (contDiff_prod (t:=univ) (fun e _=>face e))
theorem center_ratio(e:Face):faceRatio (data D 0) e=faceRatio D e:=by
  change lorentzRatio (F D _ 0) (F D _ 0) (ray D e 0) _ _=_
  rw [frame_center,frame_center,ray_center,unitRay,lorentzRatio_projective _ _ (ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (sizeSq_pos (D.nonzero e))).ne'))];rfl
theorem center_rate:rate (data D 0)=rate D:=by unfold rate;simp only [center_ratio];rfl
def atten(q:LieDomain):ℝ:= -Real.log (rate (data D q))/2
theorem actual_attenuation(γ:ℝ)(m:ℕ)(q:LieDomain)(hr:0<rate (data D q)):
    ‖vertexKernel γ (data D q) m‖=Real.exp (-m*atten D q):=by
  have H:=vertexScaling γ (data D q) m
  rw [normSq_eq_norm_sq] at H
  have E: (Real.exp (-(m:ℝ)*atten D q))^2=rate (data D q)^m:=by
    rw [←Real.exp_nat_mul];unfold atten
    rw [show (↑(2:ℕ):ℝ)*(-(m:ℝ)*(-Real.log (rate (data D q))/2))=(m:ℝ)*Real.log (rate (data D q)) by push_cast;ring,Real.exp_natCast_mul,Real.exp_log hr]
  nlinarith [Real.exp_pos (-(m:ℝ)*atten D q),norm_nonneg (vertexKernel γ (data D q) m)]
#print axioms endpoints_smooth
#print axioms density_smooth
#print axioms actual_attenuation
end
end LQG.SpinFoam.GroupHessian.OffShell
