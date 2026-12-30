import LQG.Phenomenology.ThiemannDetectorInnerRows
import LQG.Phenomenology.ThiemannDetectorOuterRows

/-! # A genuine square-integrable detector row for every positive volume
Join both rays of the *same* normalized matched mode. The zero-frequency
bound is independent of the extension, including the pure sine case;
the 1/k gain comes from the pulled-back angular test, not the mode. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW Real Filter Set MeasureTheory Complex
open scoped Topology
noncomputable section

def polU(b k:ℝ):ℝ:=Real.cos b/‖modeAmp (Real.cos b) (Real.sin b) k‖
def polV(b k:ℝ):ℝ:=Real.sin b*barrier k/‖modeAmp (Real.cos b) (Real.sin b) k‖
def spatialRow(M:Model)(b N k:ℝ):ℝ:=modeScale k*(polU b k*innerRow M N k+
   polU b k*(halfWave (outerTest M N) k).re-polV b k*(halfWave (outerTest M N) k).im)
def rowCap(M:Model)(hi:Bool)(N:ℝ):ℝ:=4*Real.sqrt wall * (if hi then M.γ+2*(6/M.γ+8*|N|/M.γ^2) else M.γ*wall+2*(2/M.γ))

theorem polar_bounded(b:ℝ){k:ℝ}(hk:0<k):|polU b k|≤1 ∧ |polV b k|≤1:=by
  let z:=modeAmp (Real.cos b) (Real.sin b) k
  have h:0<‖z‖:=norm_pos_iff.mpr (amp_ne_zero hk b)
  constructor
  · change |z.re/‖z‖|≤1;rw [abs_div,abs_of_pos h,div_le_one h];exact abs_re_le_norm _
  · change |z.im/‖z‖|≤1;rw [abs_div,abs_of_pos h,div_le_one h];exact abs_im_le_norm _

theorem row_scale_bound(M:Model)(b N:ℝ){k:ℝ}(hk:0<k):
    |spatialRow M b N k|≤4*Real.sqrt wall*(|innerRow M N k|+2*‖halfWave (outerTest M N) k‖):=by
  let x:=innerRow M N k;let z:=halfWave (outerTest M N) k
  obtain ⟨h,j⟩:=polar_bounded b hk
  have u:=mul_le_of_le_one_left (abs_nonneg x) h
  have v:=mul_le_of_le_one_left (abs_nonneg z.re) h
  have w:=mul_le_of_le_one_left (abs_nonneg z.im) j
  have B:|polU b k*x+polU b k*z.re-polV b k*z.im|≤|x|+2*‖z‖:=by
    apply (abs_sub _ _).trans
    have a:=abs_add_le (polU b k*x) (polU b k*z.re)
    simp only [abs_mul] at a ⊢
    linarith only [a,u,v,w,abs_re_le_norm z,abs_im_le_norm z]
  unfold spatialRow;rw [abs_mul,abs_of_pos (scale_pos hk)]
  exact mul_le_mul (calibrated_scale_cap hk) B (abs_nonneg _) (by positivity)

theorem full_row_cap(M:Model)(b N:ℝ){k:ℝ}(hk:0<k):
    |spatialRow M b N k|≤rowCap M false N ∧ k*|spatialRow M b N k|≤rowCap M true N:=by
  have R:=row_scale_bound M b N hk
  obtain ⟨a,h⟩:=physical_outer_bounds M N k
  obtain ⟨c,j⟩:=physical_inner_bounds M N hk
  have p:0≤4*Real.sqrt wall:=by positivity
  rw [abs_of_pos hk] at h
  constructor
  · apply R.trans;apply mul_le_mul_of_nonneg_left _ p;simpa [rowCap] using (show |innerRow M N k|+2*‖halfWave (outerTest M N) k‖≤M.γ*wall+2*(2/M.γ) by linarith only [c,a])
  · apply (mul_le_mul_of_nonneg_left R hk.le).trans
    rw [show k*(4*Real.sqrt wall*(|innerRow M N k|+2*‖halfWave (outerTest M N) k‖))=4*Real.sqrt wall*(k*|innerRow M N k|+2*(k*‖halfWave (outerTest M N) k‖)) by ring]
    apply mul_le_mul_of_nonneg_left _ p
    change _≤M.γ+2*(6/M.γ+8*|N|/M.γ^2)
    linarith only [h,j]

theorem row_measurable (M:Model)(b N:ℝ):Measurable (spatialRow M b N):=by
  have J:Continuous (outerTest M N):=continuous_iff_continuousAt.mpr fun t=>(outerTest_D M N t).continuousAt
  have O:Continuous (fun z:ℝ×ℝ=>trClock z.1 z.2*(outerTest M N z.2:ℂ)):=by unfold trClock;fun_prop
  have E:StronglyMeasurable (halfWave (outerTest M N)):=
    (O.stronglyMeasurable.integral_prod_right (ν:=(volume:Measure ℝ).restrict (Ioi 0)))
  have W:Continuous (fun z:ℝ×ℝ=>innerTest M N z.2*penetration z.1 z.2):=by
    unfold innerTest innerB innerJac innerDen penetration;fun_prop (disch:=first | exact fun _=>(Real.cosh_pos _).ne' | intro _;positivity)
  have X:StronglyMeasurable (innerRow M N):=W.stronglyMeasurable.integral_prod_right (ν:=(volume:Measure ℝ).restrict (Ioc 0 wall))
  have Z:Measurable (fun k=>‖modeAmp (Real.cos b) (Real.sin b) k‖):=by
    have E(k:ℝ):modeAmp (Real.cos b) (Real.sin b) k=(Real.cos b:ℂ)+((Real.sin b*barrier k:ℝ):ℂ)*I:=by
      apply Complex.ext <;> simp only [modeAmp,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
    simp_rw [E];have c:=barrier_cont;fun_prop
  have G:Measurable modeScale:=by
    unfold modeScale leadingNorm
    exact (measurable_const.div Real.continuous_sqrt.measurable).mul (Real.continuous_sqrt.measurable.comp barrier_cont.measurable)
  have U:Measurable (polU b):=measurable_const.div Z
  have V:Measurable (polV b):=(measurable_const.mul barrier_cont.measurable).div Z
  exact G.mul (((U.mul X.measurable).add (U.mul (Complex.continuous_re.measurable.comp E.measurable))).sub (V.mul (Complex.continuous_im.measurable.comp E.measurable)))

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.full_row_cap
