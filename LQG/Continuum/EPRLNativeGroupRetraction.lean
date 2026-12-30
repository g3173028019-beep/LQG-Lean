import LQG.Continuum.EPRLNativeFullChartBase

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open Complex Matrix Filter
open scoped Matrix Topology
set_option maxHeartbeats 500000

def coordinateRaw (x:Triple):Mat2:=raw 1 (readTriple x) 1
def retractRaw (x:Triple) (K:Mat2):Triple:=
  (x.1-Complex.log (K 1 1/(coordinateRaw x) 1 1),K 0 1/K 1 1,K 1 0/K 1 1)

theorem coordinateRaw_bottom (x:Triple):(coordinateRaw x) 1 1=Complex.exp (-x.1):=by
  simp [coordinateRaw,raw,readTriple,hi]
theorem coordinateRaw_bottom_ne (x:Triple):(coordinateRaw x) 1 1≠0:=by rw [coordinateRaw_bottom];exact Complex.exp_ne_zero _
theorem coordinateRaw_det (x:Triple):(coordinateRaw x).det=1:=det_raw one_ne_zero _ _
theorem retractRaw_base (x:Triple):retractRaw x (coordinateRaw x)=x:=by
  have hn:=coordinateRaw_bottom_ne x
  apply Prod.ext
  · change x.1-Complex.log ((coordinateRaw x) 1 1/(coordinateRaw x) 1 1)=x.1
    rw [div_self hn,Complex.log_one,sub_zero]
  · apply Prod.ext
    · change (coordinateRaw x) 0 1/(coordinateRaw x) 1 1=x.2.1
      simp [coordinateRaw,raw,readTriple,hi,Complex.exp_ne_zero]
    · change (coordinateRaw x) 1 0/(coordinateRaw x) 1 1=x.2.2
      simp [coordinateRaw,raw,readTriple,hi,Complex.exp_ne_zero]

theorem retractRaw_recovers (x:Triple) (K:Mat2) (hdet:K.det=1) (hn:K 1 1≠0):
    coordinateRaw (retractRaw x K)=K:=by
  let y:=retractRaw x K
  have he:Complex.exp (-y.1)=K 1 1:=by
    change Complex.exp (-(x.1-Complex.log (K 1 1/(coordinateRaw x) 1 1)))=_
    rw [neg_sub,sub_eq_add_neg,Complex.exp_add,Complex.exp_log (div_ne_zero hn (coordinateRaw_bottom_ne x)),coordinateRaw_bottom]
    field_simp [Complex.exp_ne_zero]
  have H11:(coordinateRaw y) 1 1=K 1 1:=(coordinateRaw_bottom y).trans he
  have H01:(coordinateRaw y) 0 1=K 0 1:=by
    simp only [coordinateRaw,raw,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,readTriple,one_mul,hi,ofReal_one]
    rw [he]
    change (K 0 1/K 1 1)*K 1 1=_
    exact div_mul_cancel₀ _ hn
  have H10:(coordinateRaw y) 1 0=K 1 0:=by
    simp only [coordinateRaw,raw,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,readTriple,one_mul,inv_one,hi,ofReal_one]
    rw [he]
    change K 1 1*(K 1 0/K 1 1)=_
    field_simp [hn]
  have H00:(coordinateRaw y) 0 0=K 0 0:=by
    have H:=coordinateRaw_det y
    rw [det_fin_two,H11,H01,H10] at H
    rw [det_fin_two] at hdet
    apply (mul_right_cancel₀ hn)
    linear_combination H-hdet
  ext a b
  fin_cases a <;> fin_cases b
  · exact H00
  · exact H01
  · exact H10
  · exact H11

/-- Actual SL2 retraction for the original Gauss chart, centred at its
current, not only reference, geometric frame. -/
def nativeRecenter (x:Triple) (V:Mat2) (s:ℝ):Triple:=
  retractRaw x (coordinateRaw x*raw 1 (readJet V) s)
theorem native_recenter_base (x:Triple) (V:Mat2):nativeRecenter x V 0=x:=by
  have H:raw 1 (readJet V) 0=1:=by rw [raw_origin];ext a b;fin_cases a <;> fin_cases b <;>simp [diagM,Matrix.one_apply]
  simp [nativeRecenter,H,retractRaw_base]
theorem native_recenter_exact (x:Triple) (V:Mat2) (s:ℝ)
    (hn:(coordinateRaw x*raw 1 (readJet V) s) 1 1≠0):
    coordinateRaw (nativeRecenter x V s)=coordinateRaw x*raw 1 (readJet V) s:=by
  apply retractRaw_recovers
  · rw [Matrix.det_mul,coordinateRaw_det,det_raw one_ne_zero,mul_one]
  · exact hn

#print axioms retractRaw_recovers
#print axioms native_recenter_exact
end
end LQG.Continuum.EPRLNativeFullChart
