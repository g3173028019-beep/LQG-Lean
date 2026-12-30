import LQG.Phenomenology.CubicalSaddleEstimate
import LQG.Phenomenology.CubicalRadialTail

/-! # Sharp singlet survival for three perpendicular large-spin loops
On the actual three-axis bouquet, with the same twice-spin n on each
edge, the exact Haar singlet fraction is asymptotic to
1/(2√(2π) n^(3/2)). By contrast, parallel frames give exactly 1/(3n+1).
The prefactor comes from SU₂ Schur moments and a uniform error bound;
no local coordinate Haar ansatz or interchange of a formal series. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph
open Real Finset Filter MeasureTheory
open scoped Topology
noncomputable section

def cubicSinglet (n:ℕ):ℝ:=keptFraction (fun _:Fin 3=>n) frames3

theorem cubic_error {m:ℕ} (hm:0 < m):
    |cubicSinglet m-scalarMoment (2*m)| ≤ (2/3:ℝ)^m+15*scalarMoment m/((m:ℝ)+2):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
  let f:SU2→ℝ:=fun g=>pattern g^(n+1)
  let b:SU2→ℝ:=fun g=>(radial g^2)^(n+1)
  have hf:Continuous f:=by
    change Continuous (fun g=>pattern g^(n+1));simp_rw [←determinant_return]
    exact returnProduct_cont .. 
  have hr:Continuous radial:=scalar_cont.pow 2
  have hb:Continuous b:=(hr.pow 2).pow (n+1)
  have ha:cubicSinglet (n+1)=∫g,f g ∂H:=by unfold cubicSinglet keptFraction;simp_rw [determinant_return];rfl
  have hu:scalarMoment (2*(n+1))=∫g,b g ∂H:=by
    unfold b radial;simp_rw [←pow_mul  _ 2 (n+1)];exact (even_pairing _).symm
  have hInt {v:SU2→ℝ} (hv:Continuous v):Integrable v H:=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW:Continuous (fun g=>(1-radial g)^2*radial g^n):=
    ((continuous_const.sub hr).pow 2).mul (hr.pow n)
  have hn:0 ≤ scalarMoment n:=by unfold scalarMoment;positivity
  have hrat:((n:ℝ)+1)*(15*scalarMoment n/(4*((n:ℝ)+2)*((n:ℝ)+3)))≤15*scalarMoment (n+1)/((n:ℝ)+1+2):=by
    rw [moment_step];field_simp; nlinarith [mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) hn]
  rw [ha,hu,←integral_sub (hInt hf) (hInt hb),Nat.cast_succ]
  calc
    _≤∫g,|f g-b g| ∂H:= by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=H) (f:=fun g=>f g-b g))
    _≤∫g,(2/3:ℝ)^(n+1)+((n:ℝ)+1)*((1-radial g)^2*radial g^n) ∂H:= by
      apply integral_mono (hInt (hf.sub hb).abs) (hInt (continuous_const.add (hW.const_mul _)))
      intro g
      change |pattern g^(n+1)-(radial g^2)^(n+1)|≤(2/3:ℝ)^(n+1)+((n:ℝ)+1)*((1-radial g)^2*radial g^n)
      simpa only [mul_assoc] using saddle_error g n
    _=(2/3:ℝ)^(n+1)+((n:ℝ)+1)*(15*scalarMoment n/(4*((n:ℝ)+2)*((n:ℝ)+3))):=by
      rw [integral_add (integrable_const _) (hInt (hW.const_mul _)),integral_const,
        probReal_univ,one_smul,integral_const_mul]
      congr 2;exact radial_tail n
    _≤_:=by simpa only [Nat.succ_eq_add_one] using add_le_add_right hrat ((2/3:ℝ)^(n+1))

theorem normalized_saddle_error :
    Tendsto (fun n:ℕ=>(cubicSinglet n-scalarMoment (2*n))*(n:ℝ)*sqrt (n:ℝ)) atTop (𝓝 0):=by
  have hex:=tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)<1)
  have hdiv:=((scalar_moment_limit.const_mul 15).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))))
  have h:=hex.add hdiv;rw [zero_add] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn':1≤(n:ℝ):=by exact_mod_cast hn
  have hs:sqrt (n:ℝ)≤n:=Real.sqrt_le_self_iff.mpr (Or.inr hn')
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have ha:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cubic_error (m:=n) (by omega)) (Nat.cast_nonneg n :0≤(n:ℝ))) (Real.sqrt_nonneg (n:ℝ))
  calc
    _≤_:=ha
    _=(2/3:ℝ)^n*(n:ℝ)*sqrt (n:ℝ)+15*(scalarMoment n*(n:ℝ)*sqrt (n:ℝ))/((n:ℝ)+2):=by ring
    _≤_:=by
      apply add_le_add_left
      calc
        _≤(2/3:ℝ)^n*(n:ℝ)*(n:ℝ):=by gcongr
        _=_:=by ring

theorem cubic_singlet_asymptotic :
    Tendsto (fun n:ℕ=>cubicSinglet n*(n:ℝ)*sqrt (n:ℝ)) atTop (𝓝 ((1/sqrt π)/(2*sqrt 2))):=by
  have hi:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop_mono (f:=id) (fun n=>by dsimp;omega) tendsto_id
  have hh:=(scalar_moment_limit.comp hi).div_const (2*sqrt 2)
  have hrad:Tendsto (fun n:ℕ=>scalarMoment (2*n)*(n:ℝ)*sqrt (n:ℝ)) atTop (𝓝 ((1/sqrt π)/(2*sqrt 2))):=by
    apply hh.congr;intro n;dsimp only [Function.comp_apply];push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)];field_simp
  have h:=normalized_saddle_error.add hrad;rw [zero_add] at h
  apply h.congr;intro n;ring

end
end LQG.Phenomenology.CubicalReduction
#print axioms LQG.Phenomenology.CubicalReduction.cubic_error
#print axioms LQG.Phenomenology.CubicalReduction.cubic_singlet_asymptotic
