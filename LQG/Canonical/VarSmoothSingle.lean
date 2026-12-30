import LQG.Canonical.VarSingle

/-! First action on any differentiable spatial test profile in the RNC
patch, not only on the affine witness. The two finite sample amplitudes
are evaluated before removing the regulator. -/
namespace LQG.Canonical.VarTetra.Smooth
noncomputable section
open Filter Topology Matrix Finset LQG.Geometry.FluxTetrahedron
abbrev Covector:=V→L[ℝ]ℝ
def directional (F:V→ℝ) (p u:V):ℝ:=fderiv ℝ F p u
def value (F:V→ℝ) (p:V) (dirs:E→V) (W:ℝ→E→Orders→ℝ) (d:ℝ):ℝ:=
  ∑j,mean (fun σ=>(W d j σ*F (p+d •dirs j)-(1/4)*F p)/d)
theorem line_slope (F:V→ℝ) (p u:V) (h:DifferentiableAt ℝ F p):
    Tendsto (fun d=>(F (p+d •u)-F p)/d) (𝓝[>] 0) (𝓝 (directional F p u)):=by
  have hs:HasDerivAt (fun d:ℝ=>p+d •u) u 0:=by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const u).const_add p)
  have hf:=h.hasFDerivAt.comp_hasDerivAt_of_eq (f:=fun d:ℝ=>p+d •u) 0 hs (by simp)
  simpa [Function.comp_def,directional,div_eq_inv_mul] using hf.tendsto_slope_zero_right

theorem weighted_slope (F:V→ℝ) (p u:V) (h:DifferentiableAt ℝ F p) {w:ℝ→ℝ}
    (hj:Tendsto (fun d=>(w d-1/4)/d) (𝓝[>] 0) (𝓝 0))
    (hw:Tendsto w (𝓝[>] 0) (𝓝 (1/4))):
    Tendsto (fun d=>(w d*F (p+d •u)-(1/4)*F p)/d) (𝓝[>] 0) (𝓝 ((1/4)*directional F p u)):=by
  have hh: Tendsto (fun d=>w d*((F (p+d •u)-F p)/d)+((w d-1/4)/d)*F p) (𝓝[>] 0)
      (𝓝 ((1/4)*directional F p u)):=by
    simpa using (hw.mul (line_slope F p u h)).add (hj.mul_const (F p))
  apply hh.congr;intro d;ring

theorem child_contract (D:Covector) (e:ℝ) (i:E):∑j,D (child e i j)=multiplier e*D (edge i):=by
  have h:∑j,child e i j=multiplier e •edge i:=by
    funext k;simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using child_sum e i k
  rw [←map_sum,h];simp

theorem second_value (F:V→ℝ) (p:V) (h:DifferentiableAt ℝ F p) {e:ℝ} (he:0<e) (hs:e<1/2) (i:E):
    Tendsto (value F p (child e i) (nestedW e i)) (𝓝[>] 0)
      (𝓝 ((1/4)*multiplier e*directional F p (edge i))):=by
  have jlim (j:E):Tendsto
      (fun d=>mean (fun σ=>(nestedW e i d j σ*F (p+d •child e i j)-(1/4)*F p)/d))
      (𝓝[>] 0) (𝓝 (mean (fun _=>(1/4)*directional F p (child e i j)))):=by
    unfold mean;apply Filter.Tendsto.div_const;apply tendsto_finsetSum;intro σ _
    exact weighted_slope F _ _ h (nested_control he hs i j σ).1 (nested_control he hs i j σ).2
  have H:=tendsto_finsetSum (univ:Finset E) (fun j _=>jlim j)
  simp_rw [mean_const,←Finset.mul_sum,directional,child_contract] at H
  unfold value directional;simpa only [mul_assoc] using H
#print axioms line_slope
#print axioms second_value
end
end LQG.Canonical.VarTetra.Smooth
