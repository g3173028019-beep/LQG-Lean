import LQG.Canonical.ADMFlatVariation
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Extract the first-order spatial derivative of the true perturbed
Christoffel symbol. A C¹ joint coefficient suffices: no unjustified
differentiation of a merely continuous second spatial derivative in s. -/
namespace LQG.Canonical.ADMVariation
open Matrix LQG.Canonical.Vendor.Lightlike Filter Topology
noncomputable section

def spacePart (F:Param→ℝ) (a:Coord) (p:Param) := fderiv ℝ F p (0,Pi.single a 1)
theorem slice_pd (F:Param→ℝ) (s:ℝ) (x:V3) (a:Coord) (hf:DifferentiableAt ℝ F (s,x)) :
    pd a (fun y=>F (s,y)) x=spacePart F a (s,x) := by
  have hfmap : HasFDerivAt (fun y:V3=>(s,y)) ((0:V3→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ V3)) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have z:=hf.hasFDerivAt.comp x hfmap
  rw [pd,show (fun y=>F (s,y))=F∘(fun y:V3=>(s,y)) from rfl,z.fderiv]
  simp [spacePart]
theorem part_cont {F:Param→ℝ} {p:Param} (hf:ContDiffAt ℝ 1 F p) (a:Coord) :
    ContinuousAt (spacePart F a) p := (hf.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const

theorem cp_zero (B:Tensor) (i j k:Coord) (y:V3) :
    factoredChris B i j k (0,y)=(1/2:ℝ)*delta B i j k y := by
  simp [factoredChris,invG,curve_zero,Matrix.one_apply,ite_mul]

theorem cp_part_zero (B:Tensor) (hb:regular B) (i j k a:Coord) (x:V3) :
    spacePart (factoredChris B i j k) a (0,x)=(1/2:ℝ)*pd a (delta B i j k) x := by
  rw [←slice_pd _ 0 x a ((chris_regular B hb x i j k).differentiableAt (by norm_num))]
  simp_rw [cp_zero]; unfold pd
  rw [fderiv_const_mul ((delta_reg B hb _ _ _).differentiable (by norm_num) x)]
  rfl

theorem simple_zero_jet {f:ℝ→ℝ} (h:ContinuousAt f 0) :
    HasDerivAt (fun s=>s*f s) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (h.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s≠0 at hs; simp [slope_def_field,hs]

theorem cp_derivative (B:Tensor) (hb:regular B) (i j k:Coord) (x:V3) :
    HasDerivAt (fun s=>Vendor.Lightlike.christoffel (curve B s) i j k x) ((1/2:ℝ)*delta B i j k x) 0 := by
  simp_rw [christoffel_factor B hb]
  rw [←cp_zero]
  exact simple_zero_jet (f:=fun s=>factoredChris B i j k (s,x)) ((chris_regular B hb x i j k).continuousAt.comp (f:=fun s:ℝ=>(s,x))
    (continuousAt_id.prodMk continuousAt_const))

theorem partial_christoffel (B:Tensor) (hb:regular B) (i j k a:Coord) (x:V3) :
    HasDerivAt (fun s=>pd a (Vendor.Lightlike.christoffel (curve B s) i j k) x)
      ((1/2:ℝ)*pd a (delta B i j k) x) 0 := by
  let F:=factoredChris B i j k
  have cr:ContDiffAt ℝ 1 F (0,x):=chris_regular B hb x i j k
  have line : ContinuousAt (fun s:ℝ=>(s,x)) 0 := continuousAt_id.prodMk continuousAt_const
  have evt : ∀ᶠ s:ℝ in 𝓝 0,ContDiffAt ℝ 1 F (s,x) := line.tendsto.eventually (cr.eventually (by simp))
  have same : (fun s=>pd a (Vendor.Lightlike.christoffel (curve B s) i j k) x) =ᶠ[𝓝 0]
      (fun s=>s*spacePart F a (s,x)) := by
    filter_upwards [evt] with s hs
    have he : (Vendor.Lightlike.christoffel (curve B s) i j k)=(fun y=>s*F (s,y)) :=
      funext fun y=>christoffel_factor B hb s y i j k
    have d:DifferentiableAt ℝ F (s,x):=hs.differentiableAt (by norm_num)
    have sl:DifferentiableAt ℝ (fun y=>F (s,y)) x := d.comp x (differentiableAt_const s |>.prodMk differentiableAt_id)
    rw [he,←slice_pd F s x a d]; unfold pd; rw [fderiv_const_mul sl]; rfl
  rw [←cp_part_zero B hb i j k a x]
  exact (simple_zero_jet (f:=fun s=>spacePart F a (s,x)) ((part_cont cr a).comp (f:=fun s:ℝ=>(s,x)) line)).congr_of_eventuallyEq same

#print axioms partial_christoffel
end
end LQG.Canonical.ADMVariation
