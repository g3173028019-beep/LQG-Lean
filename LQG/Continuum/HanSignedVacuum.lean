import LQG.Continuum.HanWilsonPulses
import LQG.Continuum.HanPointwiseReality
/-! A true sign problem in the finite Lorentzian ensemble. The compact
two-pulse example lifts to the interior of the full Haar support, so its
negative contribution is not a measure-zero feature of zero boosts.
This proves strict cancellation, not a vanishing partition function. -/
noncomputable section
open Complex Finset Matrix MeasureTheory
namespace LQG.Continuum.HanPolar
open CubeStar MatrixClass LQG.Kinematics.Graph LQG.SpinFoam LQG.SpinFoam.Edge
variable {V:Type*}[Fintype V][AddCommGroup V]
def liftedCompact (δ:Axis→V)(U:Links V):CubeStar.Field V:=fun v i=>embed (incomingShift δ U v i)
theorem shifted_unit (δ:Axis→V)(U:Links V):effective δ (incomingShift δ U)=U:=by
  have k:=effective_shift δ (1:RField V) U
  have e:effective δ (1:RField V)=1:=by
    have P:pad (1:RField V)=1:=by funext v i;induction i using Fin.cases <;> rfl
    funext i;simp [effective,P,rotateLinks]
  simpa [e] using k
theorem compact_lift (δ:Axis→V)(A:ℕ)(l g:ℝ)(U:Links V):
 fullModel δ A l g (liftedCompact δ U)=microModel δ A l g 1 U:=by
  have h:pinned (liftedCompact δ U)=retag (1:Fld V) (pad (incomingShift δ U)):=by
    funext v i;induction i using Fin.cases with
    | zero=>simp [pinned,pin,retag,pad]
    | succ i=>simp [pinned,pin,liftedCompact,retag,pad]
  rw [fullModel,h,model_retag,←effective,shifted_unit]
theorem real_sign_loss {X:Type*}[MeasurableSpace X][TopologicalSpace X][OpensMeasurableSpace X]
 {μ:Measure X}[μ.IsOpenPosMeasure]{f:X→ℝ}(c:Continuous f)(i:Integrable f μ)
 {good bad:X}(hg:0<f good)(hb:f bad<0): |∫x,f x ∂μ|<∫x,|f x| ∂μ:=by
  have P:0<∫x,|f x|+f x ∂μ:=by
    refine (integral_pos_iff_support_of_nonneg (f:=fun x:X=>|f x|+f x) (fun x=>by change 0≤|f x|+f x;linarith only [neg_abs_le (f x)]) (i.abs.add i)).mpr ?_
    apply IsOpen.measure_pos _ (c.abs.add c).isOpen_support;refine ⟨good,?_⟩
    change |f good|+f good≠0;rw [abs_of_pos hg];linarith
  have N:0<∫x,|f x|-f x ∂μ:=by
    refine (integral_pos_iff_support_of_nonneg (f:=fun x:X=>|f x|-f x) (fun x=>sub_nonneg.mpr (le_abs_self (f x))) (i.abs.sub i)).mpr ?_
    apply IsOpen.measure_pos _ (c.abs.sub c).isOpen_support;refine ⟨bad,?_⟩
    change |f bad|-f bad≠0;rw [abs_of_neg hb];linarith
  rw [integral_add i.abs i] at P;rw [integral_sub i.abs i] at N
  exact abs_lt.mpr ⟨by linarith,by linarith⟩
theorem complex_sign_loss {X:Type*}[MeasurableSpace X][TopologicalSpace X][OpensMeasurableSpace X]
 {μ:Measure X}[μ.IsOpenPosMeasure](F:X→ℂ)(c:Continuous F)(I:Integrable F μ)
 (h:∀x,((F x).re:ℂ)=F x){good bad:X}(p:0<(F good).re)(q:(F bad).re<0):
 ‖∫x,F x ∂μ‖<∫x,‖F x‖ ∂μ:=by
  have eq:(∫x,F x ∂μ)=Complex.ofReal (∫x,(F x).re ∂μ):=
    (integral_congr_ae (Filter.Eventually.of_forall (fun x=>(h x).symm))).trans integral_complex_ofReal
  have nn(x:X):‖F x‖=|(F x).re|:=calc
    ‖F x‖=‖((F x).re:ℂ)‖:=congrArg norm (h x).symm
    _=_:=by simp
  rw [eq,Complex.norm_real,Real.norm_eq_abs];simp_rw [nn]
  exact real_sign_loss (μ:=μ) (f:=fun x=>(F x).re) (Complex.continuous_re.comp c) I.re p q
theorem full_L1 (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ):
 Integrable (fullModel δ A l g) (siteMeasure V):=by
  refine ⟨(full_cont δ A l g).aestronglyMeasurable,?_⟩
  exact (microscopic_polar δ A l g (f:=fun z:ℂ=>‖z‖ₑ) measurable_enorm).trans_lt (source_mass_finite δ ha hl g)
theorem full_reality (δ:Axis→V)(A:ℕ)(l g:ℝ)(X:CubeStar.Field V):
 Complex.ofReal (fullModel δ A l g X).re=fullModel δ A l g X:=
 Complex.conj_eq_iff_re.mp (configuration_real δ A l g (pinned X) 1)
theorem negative_lifted {l:ℝ}(hl:0<l)(g:ℝ):∃X:CubeStar.Field (NBox 1),(fullModel (step 2) 4 l g X).re<0:=by
  refine ⟨liftedCompact (step 2) (twoPulses (torusExp (Real.pi/3))),?_⟩
  rw [compact_lift,negative_compact_pulse hl];norm_num
theorem two_signs_cancel (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ){bad:CubeStar.Field V}
 (negative:(fullModel δ A l g bad).re<0):
 ‖∫X,fullModel δ A l g X ∂siteMeasure V‖<∫X,‖fullModel δ A l g X‖ ∂siteMeasure V:=by
  letI : Measure.IsOpenPosMeasure starHaar:=by unfold starHaar;infer_instance
  letI : Measure.IsOpenPosMeasure (siteMeasure V):=by unfold siteMeasure;infer_instance
  have p:0<(fullModel δ A l g (1:CubeStar.Field V)).re:=by rw [full_unit δ ha hl];exact zero_lt_one
  exact complex_sign_loss (μ:=siteMeasure V) (fullModel δ A l g) (full_cont δ A l g) (full_L1 δ ha hl g)
    (full_reality δ A l g) (good:=(1:CubeStar.Field V)) (bad:=bad) p negative
/-- Concrete evaluation-ready certificate: the only premise consumed by the
general strict-cancellation theorem (a negative configuration) is witnessed
on the actual side-two torus. -/
theorem actual_negative_certificate {l:ℝ}(hl:0<l)(g:ℝ):
 ∃X:CubeStar.Field (NBox 1),(fullModel (step 2) 4 l g X).re<0:=negative_lifted hl g
#print axioms compact_lift
#print axioms actual_negative_certificate
#print axioms two_signs_cancel
end LQG.Continuum.HanPolar

