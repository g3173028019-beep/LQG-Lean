import LQG.Canonical.VarSmoothSingle
import LQG.Canonical.VarCommutator

/-! The regular-tetrahedron readout for arbitrary C¹ scalar profile and
differentiable lapses: full smearing antisymmetry, arbitrary directions,
no restriction that one lapse vanish at the marked vertex. -/
namespace LQG.Canonical.VarTetra.Smooth
open Matrix Filter Topology Finset LQG.Geometry.FluxTetrahedron
noncomputable section
def omega (N M:V→ℝ) (i:E):ℝ:=N 0*directional M 0 (edge i)-M 0*directional N 0 (edge i)
def quotient (N M:V→ℝ) (e:ℝ) (i:E):ℝ:=(N 0*M (e •edge i)-M 0*N (e •edge i))/e
def productTerm (F N M:V→ℝ) (e d:ℝ) (i:E):ℝ:=
 N 0*((mean (fun σ=>firstW e i σ))*M (e •edge i)*value F (e •edge i) (child e i) (nestedW e i) d-
      (1/4)*M 0*value F 0 edge firstW d)/e
def bracket (lv:ℝ) (F N M:V→ℝ) (e d:ℝ):ℝ:=
  cH^2*lv^2*∑i,(productTerm F N M e d i-productTerm F M N e d i)
def innerProfile (lv:ℝ) (F N M:V→ℝ) (e:ℝ):ℝ:=
 cH^2*lv^2*∑i,(weight e*quotient N M e i)*((1/4)*multiplier e*directional F (e •edge i) (edge i))
def continuum (lv:ℝ) (F N M:V→ℝ):ℝ:=
 cH^2*lv^2*∑i,(1/4)*omega N M i*directional F 0 (edge i)

theorem cancels_parent (F N M:V→ℝ) {e:ℝ} (he:0<e) (hs:e<1/2) (d:ℝ) (i:E):
    productTerm F N M e d i-productTerm F M N e d i=
    (weight e*quotient N M e i)*value F (e •edge i) (child e i) (nestedW e i) d:=by
  unfold productTerm quotient;simp_rw [first_weight he hs,mean_const];ring
theorem smear_jet (N M:V→ℝ) (hN:DifferentiableAt ℝ N 0) (hM:DifferentiableAt ℝ M 0) (i:E):
    Tendsto (fun e=>quotient N M e i) (𝓝[>] 0) (𝓝 (omega N M i)):=by
  have h:=((line_slope M 0 (edge i) hM).const_mul (N 0)).sub ((line_slope N 0 (edge i) hN).const_mul (M 0))
  unfold omega
  apply h.congr;intro e;unfold quotient;simp only [zero_add];ring

theorem inner_bracket (lv:ℝ) (F N M:V→ℝ) (h:Differentiable ℝ F) {e:ℝ} (he:0<e) (hs:e<1/2):
    Tendsto (bracket lv F N M e) (𝓝[>] 0) (𝓝 (innerProfile lv F N M e)):=by
  unfold bracket innerProfile;simp_rw [cancels_parent F N M he hs]
  exact (tendsto_finsetSum univ (fun (i:E) _=>
    (second_value F _ (h _) he hs i).const_mul _)).const_mul _

theorem outer_bracket (lv:ℝ) (F N M:V→ℝ) (h:ContDiff ℝ 1 F) (hN:DifferentiableAt ℝ N 0)
    (hM:DifferentiableAt ℝ M 0):Tendsto (innerProfile lv F N M) (𝓝[>] 0) (𝓝 (continuum lv F N M)):=by
  have wg:Tendsto weight (𝓝[>] (0:ℝ)) (𝓝 (1/4)):=by
    have hc:Continuous weight:=by unfold weight;fun_prop
    simpa [weight] using (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have cc:Tendsto multiplier (𝓝[>] (0:ℝ)) (𝓝 4):=by
    have eq:multiplier 0=4:=by norm_num [multiplier,cone_zero]
    rw [←eq];exact (multiplier_cont.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have grad (i:E):Tendsto (fun e:ℝ=>directional F (e •edge i) (edge i)) (𝓝[>] 0)
      (𝓝 (directional F 0 (edge i))):=by
    have hc:ContinuousAt (fun p:V=>directional F p (edge i)) 0:=
      ((h.contDiffAt (x:=0)).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    have path:Tendsto (fun e:ℝ=>e •edge i) (𝓝[>] 0) (𝓝 0):=by
      have hd:Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hd.smul_const (edge i)
    exact hc.tendsto.comp path
  unfold innerProfile continuum
  apply Filter.Tendsto.const_mul
  apply tendsto_finsetSum;intro i _
  have t:=(wg.mul (smear_jet N M hN hM i)).mul (((cc.const_mul (1/4:ℝ)).mul (grad i)))
  norm_num at t;exact t

/-- Independent smeared shift, still using the bare spin and the regulated
loop scale rather than defining it out of the commutator. -/
def shift (lv:ℝ) (F N M:V→ℝ) (e:ℝ):ℝ:=
 (2/(4*Real.pi/3)^2)*lv^2*∑i,omega N M i*((1/2:ℝ)*(1/2+1))*
   ((F (e •edge i)-F 0)/((128*((1/2:ℝ)*(1/2+1))/4)*e))
theorem shift_limit (lv:ℝ) (F N M:V→ℝ) (h:DifferentiableAt ℝ F 0):
   Tendsto (shift lv F N M) (𝓝[>] 0) (𝓝 (continuum lv F N M)):=by
  have hfg (i:E):Tendsto (fun e=>omega N M i*((1/2:ℝ)*(1/2+1))*
    ((F (e •edge i)-F 0)/((128*((1/2:ℝ)*(1/2+1))/4)*e))) (𝓝[>] 0)
    (𝓝 ((omega N M i/32)*directional F 0 (edge i))):=by
    apply ((line_slope F 0 (edge i) h).const_mul (omega N M i/32)).congr
    intro e;simp only [zero_add];ring
  have H:=(tendsto_finsetSum univ (fun (i:E) _=>hfg i)).const_mul ((2/(4*Real.pi/3)^2)*lv^2)
  have normed :(2/(4*Real.pi/3)^2)*lv^2*∑i,(omega N M i/32)*directional F 0 (edge i)=continuum lv F N M:=by
    unfold continuum cH;rw [Finset.mul_sum,Finset.mul_sum]
    apply sum_congr rfl;intro i _;ring
  rw [normed] at H;exact H
#print axioms inner_bracket
#print axioms outer_bracket
#print axioms shift_limit
end
end LQG.Canonical.VarTetra.Smooth
