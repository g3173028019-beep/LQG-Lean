import LQG.SpinFoam.AnnularAmplitude

/-! Joint-scale integration by parts for the moving annulus. Extra
parameters can include the removable Gaussian regulator. No derivative
in these parameters is taken in the integral: what is needed is a joint
smooth, nonvanishing normalized symbol on the amplitude support. -/
namespace LQG.SpinFoam.KernelIBP
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
noncomputable section
variable {E P:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
variable [NormedAddCommGroup P][NormedSpace ℝ P][FiniteDimensional ℝ P]
variable [MeasurableSpace E][BorelSpace E] (μ:Measure E)[μ.IsAddHaarMeasure]
def rescale(f:E→ℂ)(r:ℝ)(y:E):ℂ:=f (r • y)
theorem parameter_ibp{F:P→E→ℂ}{σ:P→ℝ}{G:P×E→ℂ}(v:E)(b:P)(sp:0<σ b)(fs:ContDiff ℝ ∞ (F b))(gs:ContDiff ℝ ∞ G)
    (D:∀y,dir (F b) v y=(σ b:ℂ)*G (b,y))(A:P×E→ℂ)(a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(nz:∀q∈tsupport A,G q≠0)(m:ℕ):
    ((m+1:ℕ):ℂ)*(σ b:ℂ)*moment μ (F b) (fun y=>A (b,y)) m =
    -moment μ (F b) (fun y=>tangentAmp A G v (b,y)) (m+1):=by
  let X:=fun y=>A (b,y);let T:=divided A G
  have xs:ContDiff ℝ ∞ X:=a.comp (contDiff_const.prodMk contDiff_id)
  have xc:HasCompactSupport X:=slice_compact ac b
  have ts:ContDiff ℝ ∞ T:=div_smooth a gs nz
  have z:(σ b:ℂ)≠0:=Complex.ofReal_ne_zero.mpr sp.ne'
  have supp(y:E)(hy:y∈tsupport X):G (b,y)≠0:=nz _ (tsupport_comp_subset_preimage (f:=fun y:E=>(b,y)) A (continuous_const.prodMk continuous_id) hy)
  have ok(y:E)(hy:y∈tsupport X):dir (F b) v y≠0:=by rw [D];exact mul_ne_zero z (supp y hy)
  have identity:primitive (F b) X v=(fun y=>(σ b:ℂ)⁻¹ • T (b,y)):=by
    funext y;simp only [primitive,D,T,divided,X,smul_eq_mul,div_eq_mul_inv,mul_inv_rev];ring
  have scaledTransfer(y:E):(σ b:ℂ)*transfer (F b) X v y=tangentAmp A G v (b,y):=by
    change (σ b:ℂ)*fderiv ℝ (primitive (F b) X v) y v = _
    rw [identity]
    change (σ b:ℂ)*fderiv ℝ ((σ b:ℂ)⁻¹ • (fun y:E=>T (b,y))) y v=_
    rw [fderiv_const_smul_field]
    change (σ b:ℂ)*((σ b:ℂ)⁻¹ *dir (fun y:E=>T (b,y)) v y)=_
    rw [slice_dir ts,←mul_assoc,mul_inv_cancel₀ z,one_mul];rfl
  have J:(σ b:ℂ)*moment μ (F b) (transfer (F b) X v) (m+1)=moment μ (F b) (fun y=>tangentAmp A G v (b,y)) (m+1):=by
    simp only [moment,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro y;dsimp only;rw [←scaledTransfer y];ring
  have e:=kernel_ibp μ fs xs xc ok m
  calc _=(σ b:ℂ)*(((m+1:ℕ):ℂ)*moment μ (F b) X m):=by ring
       _= - _:=by rw [e,mul_neg,J]
theorem parameter_order{F:P→E→ℂ}{σ:P→ℝ}{G:P×E→ℂ}(v:E)(T:Set P)(sp:∀b∈T,0<σ b)(fs:∀b∈T,ContDiff ℝ ∞ (F b))
    (gs:ContDiff ℝ ∞ G)(D:∀b∈T,∀y,dir (F b) v y=(σ b:ℂ)*G (b,y))(bd:∀b∈T,∀y,‖F b y‖≤1)(N:ℕ)(A:P×E→ℂ)
    (a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(nz:∀q∈tsupport A,G q≠0):
    ∃C:ℝ,0≤C ∧ ∀b∈T,∀m:ℕ,((m:ℝ)*σ b)^N*‖moment μ (F b) (fun y=>A (b,y)) m‖≤C:=by
  induction N generalizing A with
  | zero =>
    obtain ⟨c,c0,cb⟩:=family_bound μ a ac
    exact ⟨c,c0,fun b hb m=>by simpa using cb b (F b) (bd b hb) m⟩
  | succ N ih =>
    let B:=tangentAmp A G v
    obtain ⟨bs,bc,sub⟩:=tangent_control a gs ac nz v
    obtain ⟨c,c0,H⟩:=ih B bs bc (fun q h=>nz q (sub h))
    refine ⟨c,c0,?_⟩;intro b hb m
    have e:=congrArg norm (parameter_ibp μ v b (sp b hb) (fs b hb) gs (D b hb) A a ac nz m)
    simp only [norm_mul,norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sp b hb),norm_neg] at e
    have sn:= (sp b hb).le
    have hm:(m:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast Nat.le_succ m
    have up:(m:ℝ)*σ b≤((m+1:ℕ):ℝ)*σ b:=by gcongr
    let M:=‖moment μ (F b) (fun y=>A (b,y)) m‖
    rw [pow_succ,mul_assoc]
    calc ((m:ℝ)*σ b)^N*(((m:ℝ)*σ b)*M) ≤ (((m+1:ℕ):ℝ)*σ b)^N*((((m+1:ℕ):ℝ)*σ b)*M):=by gcongr
         _≤c:=by rw [show (((m+1:ℕ):ℝ)*σ b)*M=‖moment μ (F b) (fun y=>B (b,y)) (m+1)‖ from e];exact H b hb (m+1)
theorem patch_uniform{f:E→ℂ}(s:ContDiff ℝ ∞ f)(fg:fderiv ℝ f 0=0)(bd:∀x,‖f x‖≤1)(v:E)(N:ℕ)(A:ℝ×E→ℂ)
    (a:ContDiff ℝ ∞ A)(ac:HasCompactSupport A)(nz:∀q∈tsupport A,radialGrad f v q≠0):
    ∃C:ℝ,0≤C ∧ ∀(r:ℝ),0<r→∀m:ℕ,((m:ℝ)*r^2)^N*‖moment μ (rescale f r) (fun y=>A (r,y)) m‖≤C:=by
  apply parameter_order μ (F:=rescale f) (σ:=fun r:ℝ=>r^2) v (Set.Ioi 0) (fun r hr=>sq_pos_of_pos hr) (fun r _=>s.comp (contDiff_const.smul contDiff_id)) (smooth_radialGrad s v) _ (fun r _ y=>bd _) N A a ac nz
  intro r _ y;exact (scaled_direction s fg r y v).trans (by simp [Complex.real_smul])
#print axioms parameter_ibp
#print axioms parameter_order
#print axioms patch_uniform
end
end LQG.SpinFoam.KernelIBP
