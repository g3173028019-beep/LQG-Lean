import LQG.SpinFoam.ShiftedPhysicalInsertion
import LQG.SpinFoam.VertexContinuity
/-! The Barrett face coefficient c(k,ρ) itself changes at finite m;
it is not legal simply to keep the cancellation valid at ρ=γk.
The exact ratio tends to one, whereas the order-one phase insertion
need not. The vertex below uses the public coherent propagator at the
ACTUAL principal label and its exact normalized k,ρ coefficient per face. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Set Finset Filter MeasureTheory GroupHessian CriticalConfiguration Laplace
open scoped Topology
noncomputable section
def effective(γ d:ℝ)(n m:ℕ):ℝ:=γ+2*d/(n:ℝ)/(m:ℝ)
def weightRatio(γ:ℝ)(δ:Face→ℝ)(n:Face→ℕ)(m:ℕ):ℂ:=∏e,coherentPhase (effective γ (δ e) (n e) m)/coherentPhase γ
def modelAmplitude(γ:ℝ)(δ:Face→ℝ)(D:Boundary)(m cross:ℕ):ℂ:=(-1:ℂ)^cross*(∫G,∏e:Face,propagator (effective γ (δ e) (D.twoSpin e) m) (scaledBoundary D m) G e ∂gaugeHaar)
lemma phase_ne(γ:ℝ):coherentPhase γ≠0:=norm_pos_iff.mp ((coherentPhase_norm γ) ▸ inv_pos.mpr Real.pi_pos)
lemma ratio_tends(γ:ℝ)(δ:Face→ℝ)(n:Face→ℕ):Tendsto (weightRatio γ δ n) atTop (𝓝 1):=by
  have H(e:Face):Tendsto (fun m:ℕ=>effective γ (δ e) (n e) m) atTop (𝓝 γ):=by
    have q:=((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (2*δ e/(n e:ℝ))).const_add γ
    simpa only [effective,mul_one_div,mul_zero,add_zero] using q
  have normLimit (e:Face):Tendsto (fun m:ℕ=>coherentPhase (effective γ (δ e) (n e) m)/coherentPhase γ) atTop (𝓝 1):=by
    simpa only [Function.comp_apply,div_self (phase_ne γ)] using ((coherentPhase_continuous.tendsto γ).comp (H e)).div_const (coherentPhase γ)
  change Tendsto (fun m:ℕ=>∏e:Face,(coherentPhase (effective γ (δ e) (n e) m)/coherentPhase γ)) atTop (𝓝 1)
  simpa only [prod_const_one] using tendsto_finsetProd univ (fun e _=>normLimit e)
lemma principal_exact(γ d:ℝ)(n m:ℕ)(np:0<n)(mp:0 < m):effective γ d n m*(((n*m:ℕ):ℝ)/2)=γ*((n*m:ℕ):ℝ)/2+d:=by
  have a:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr np.ne';have b:(m:ℝ)≠0:=Nat.cast_ne_zero.mpr mp.ne';unfold effective;push_cast;field_simp [a,b]
lemma label_exact(γ:ℝ)(δ:Face→ℝ)(D:VertexDatum)(m:ℕ)(e:Face)(np:0<D.twoSpin e):shiftLabel (effective γ (δ e) (D.twoSpin e) m) 0 D e=drifting (shiftLabel γ 0 D) δ m e:=by
  cases m with
  | zero=>simp [effective,shiftLabel,drifting]
  | succ m=>have a:(D.twoSpin e:ℝ)≠0:=Nat.cast_ne_zero.mpr np.ne';unfold effective shiftLabel drifting;push_cast;field_simp [a,show (m:ℝ)+1≠0 by positivity];ring
lemma normalized_prod(γ:ℝ)(δ:Face→ℝ)(D:VertexDatum)(pos:∀e,0<D.twoSpin e)(m:ℕ)(G:FourFrames):
    (∏e:Face,propagator (effective γ (δ e) (D.twoSpin e) m) (scaledBoundary (labelData D) m) (exchange G) e)=
    weightRatio γ δ D.twoSpin m * (spinFactors γ D.twoSpin m*bare4 D (drifting (shiftLabel γ 0 D) δ m) m G):=by
  unfold weightRatio spinFactors bare4;rw [←prod_mul_distrib,←prod_mul_distrib];apply prod_congr rfl;intro e _
  rw [density_edge,label_exact _ _ _ _ _ (pos _)];field_simp [phase_ne γ]
lemma model_equals_zeroShift(γ:ℝ)(D:VertexDatum)(m cross:ℕ):modelAmplitude γ (fun _=>0) (labelData D) m cross=canonicalAmplitude D γ m cross:=by simp [modelAmplitude,effective,canonicalAmplitude,vertexAmplitude]
#print axioms principal_exact
#print axioms normalized_prod
#print axioms ratio_tends
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
