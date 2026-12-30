import LQG.SpinFoam.AnnularAmplitude

/-! A true regulated kernel h(s,x) may depend on an additional parameter
s. Its radial derivative symbol extends smoothly JOINTLY in s,r,y at
the origin. This is needed to bound the same dyadic shells before and
after removing the Gaussian; a fixed-ε constant is not sufficient. -/
namespace LQG.SpinFoam.KernelIBP
open MeasureTheory Set Filter Function
open scoped ContDiff Topology
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
abbrev Twin:=ℝ×ℝ
def movingSlope(h:ℝ×E→ℂ)(v:E)(q:Twin×E)(t:ℝ):ℂ:=
  fderiv ℝ (dir h (0,v)) (q.1.1,t • (q.1.2 • q.2)) (0,q.2)
def movingSymbol(h:ℝ×E→ℂ)(v:E)(q:Twin×E):ℂ:=∫t in (0:ℝ)..1,movingSlope h v q t
theorem movingSlope_smooth{h:ℝ×E→ℂ}(s:ContDiff ℝ ∞ h)(v:E):ContDiff ℝ ∞ (Function.uncurry (movingSlope h v)):=by
  have g:ContDiff ℝ ∞ (dir h (0,v)):=(s.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have d:ContDiff ℝ ∞ (fderiv ℝ (dir h (0,v))):=g.fderiv_right (by simp)
  let q:=fun (x:(Twin×E)×ℝ)=>x.1
  have cl:ContDiff ℝ ∞ q:=contDiff_fst
  have s0:=cl.fst.fst;have r:=cl.fst.snd;have y:=cl.snd
  exact (d.comp (s0.prodMk (contDiff_snd.smul (r.smul y)))).clm_apply (contDiff_const.prodMk y)
theorem movingSymbol_smooth{h:ℝ×E→ℂ}(s:ContDiff ℝ ∞ h)(v:E):ContDiff ℝ ∞ (movingSymbol h v):=by
  have J:= (movingSlope_smooth s v).parametric_integral (μ:=(volume:Measure ℝ)) (k:=Set.Icc 0 1) (s₀:=Set.Ioc 0 1) isCompact_Icc Ioc_subset_Icc_self (by simp)
  unfold movingSymbol;simp only [intervalIntegral.integral_of_le zero_le_one];exact J
theorem moving_as_radial{h:ℝ×E→ℂ}(hs:ContDiff ℝ ∞ h)(v y:E)(s r:ℝ):
    movingSymbol h v ((s,r),y)=radialGrad (fun x=>h (s,x)) v (r,y):=by
  have g:ContDiff ℝ ∞ (dir h (0,v)):=(hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have dk:dir (fun x=>h (s,x)) v=fun x=>dir h (0,v) (s,x):=funext (fun x=>slice_dir hs v x s)
  unfold movingSymbol radialGrad;congr 1;funext t
  change dir (dir h (0,v)) (0,y) (s,t • (r • y)) = dir (dir (fun x=>h (s,x)) v) y (t • (r • y))
  rw [dk,slice_dir g]
theorem moving_mass_direction{h:ℝ×E→ℂ}(hs:ContDiff ℝ ∞ h)(v y:E)(s r:ℝ)(zero:fderiv ℝ (fun x=>h (s,x)) 0=0):
    dir (fun x=>h (s,r • x)) v y=(r:ℂ)^2*movingSymbol h v ((s,r),y):=by
  rw [moving_as_radial hs]
  exact (scaled_direction (hs.comp (contDiff_const.prodMk contDiff_id)) zero r y v).trans (by simp [Complex.real_smul,Function.comp_def])
#print axioms movingSymbol_smooth
#print axioms moving_mass_direction
end
end LQG.SpinFoam.KernelIBP
