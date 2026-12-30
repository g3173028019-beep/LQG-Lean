import LQG.Continuum.HanRawPhysicalBox
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Domain audit for Han's actual physical-size prescription (28)–(29):
L/ℒ→ℓ>0 is exponentially outside V log(m)=o(m). For a proposed
UNIFORM per-exception estimate q^m a four-dimensional union bound has
a sharp exponential threshold; an uninformative bound is not evidence
that a defect is actually present. No thermodynamic limit is assumed. -/
noncomputable section
open Filter Real
open scoped Topology
namespace LQG.Continuum.HanBulk
theorem physical_log_slope (Λ L:ℕ→ℝ){α ℓ:ℝ}(lp:0<ℓ)(P:∀ᶠm in atTop,0<Λ m ∧ 0<L m)
 (corr:Tendsto (fun m:ℕ=>log (Λ m)/(m:ℝ)) atTop (𝓝 α))
 (box:Tendsto (fun m:ℕ=>L m/Λ m) atTop (𝓝 ℓ)):
 Tendsto (fun m:ℕ=>log (L m)/(m:ℝ)) atTop (𝓝 α):=by
  have g:Tendsto (fun m:ℕ=>log (L m/Λ m)) atTop (𝓝 (log ℓ)):=(continuousAt_log lp.ne').tendsto.comp box
  have a:=g.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b:=corr.add a;rw [add_zero] at b
  refine b.congr' ?_;filter_upwards [P] with m p
  rw [Real.log_div p.2.ne' p.1.ne'];ring
theorem scale_from_rate (w:ℕ→ℝ){a:ℝ}(p:∀ᶠm in atTop,0<w m)
 (g:Tendsto (fun m:ℕ=>log (w m)/(m:ℝ)) atTop (𝓝 a))(h:0<a):Tendsto w atTop atTop:=by
  have A:=g.pos_mul_atTop h (tendsto_natCast_atTop_atTop (R:=ℝ))
  have q:Tendsto (fun m:ℕ=>log (w m)) atTop atTop:=by
    refine A.congr' ?_;filter_upwards [eventually_gt_atTop (0:ℕ)] with m H
    exact div_mul_cancel₀ _ (by exact_mod_cast H.ne')
  refine (tendsto_exp_atTop.comp q).congr' ?_;filter_upwards [p] with m H;exact exp_log H
theorem decay_from_rate (w:ℕ→ℝ){a:ℝ}(p:∀ᶠm in atTop,0<w m)
 (g:Tendsto (fun m:ℕ=>log (w m)/(m:ℝ)) atTop (𝓝 a))(h:a<0):Tendsto w atTop (𝓝 0):=by
  have gg:Tendsto (fun m:ℕ=>log ((w m)⁻¹)/(m:ℝ)) atTop (𝓝 (-a)):=by simpa only [Real.log_inv,neg_div] using g.neg
  have Q:=scale_from_rate (fun m=>(w m)⁻¹) (p.mono fun _ H=>inv_pos.mpr H) gg (neg_pos.mpr h)
  simpa only [Function.comp_def,inv_inv] using tendsto_inv_atTop_zero.comp Q
theorem four_volume_rate {L:ℕ→ℝ}{α q:ℝ}(P:∀ᶠm in atTop,0<L m)(qp:0<q)
 (g:Tendsto (fun m:ℕ=>log (L m)/(m:ℝ)) atTop (𝓝 α)):
 Tendsto (fun m:ℕ=>log ((L m)^4*q^m)/(m:ℝ)) atTop (𝓝 (4*α+log q)):=by
  have A: Tendsto (fun m:ℕ=>(4:ℝ)*(log (L m)/(m:ℝ))+log q) atTop (𝓝 (4*α+log q)):=(g.const_mul 4).add_const _
  refine A.congr' ?_;filter_upwards [P,eventually_gt_atTop (0:ℕ)] with m p H
  have hn:(m:ℝ)≠0:=by exact_mod_cast H.ne'
  rw [log_mul (pow_pos p _).ne' (pow_pos qp _).ne',log_pow,log_pow];push_cast;field_simp
theorem union_bound_cutoff {L:ℕ→ℝ}{α q:ℝ}(P:∀ᶠm in atTop,0<L m)(qp:0<q)
 (g:Tendsto (fun m:ℕ=>log (L m)/(m:ℝ)) atTop (𝓝 α)):
 (q<Real.exp (-4*α)→Tendsto (fun m:ℕ=>(L m)^4*q^m) atTop (𝓝 0)) ∧
 (Real.exp (-4*α)<q→Tendsto (fun m:ℕ=>(L m)^4*q^m) atTop atTop):=by
  have w:=four_volume_rate P qp g
  have posp:∀ᶠm:ℕ in atTop,0<(L m)^4*q^m:=P.mono fun m p=>mul_pos (pow_pos p _) (pow_pos qp _)
  constructor
  · intro h;apply decay_from_rate _ posp w
    have z:log q< -4*α:=(Real.log_lt_iff_lt_exp qp).mpr h;linarith
  · intro h;apply scale_from_rate _ posp w
    have z:-4*α<log q:=(Real.lt_log_iff_exp_lt qp).mpr h;linarith
theorem excludes_slow_volume (L:ℕ→ℝ){α:ℝ}(ap:0<α)(P:∀ᶠm in atTop,0<L m)
 (g:Tendsto (fun m:ℕ=>log (L m)/(m:ℝ)) atTop (𝓝 α)):
 Tendsto (fun m:ℕ=>(L m)^4*log (m:ℝ)/(m:ℝ)) atTop atTop:=by
  have t:Tendsto (fun m:ℕ=>log (m:ℝ)/(m:ℝ)) atTop (𝓝 0):=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have a: Tendsto (fun m:ℕ=>log ((L m)^4/(m:ℝ))/(m:ℝ)) atTop (𝓝 (4*α)):=by
    have z:=(g.const_mul 4).sub t;rw [sub_zero] at z
    refine z.congr' ?_;filter_upwards [P,eventually_gt_atTop (0:ℕ)] with m p h
    rw [log_div (pow_pos p _).ne' (by exact_mod_cast h.ne'),log_pow];push_cast;ring
  have p:∀ᶠm:ℕ in atTop,0<(L m)^4/(m:ℝ):=by
    filter_upwards [P,eventually_gt_atTop (0:ℕ)] with m p h;exact div_pos (pow_pos p _) (by exact_mod_cast h)
  have v:=scale_from_rate _ p a (by positivity)
  have ll:Tendsto (fun m:ℕ=>log (m:ℝ)) atTop atTop:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (v.atTop_mul_atTop₀ ll).congr (fun n=>by ring)
#print axioms union_bound_cutoff
#print axioms excludes_slow_volume
end LQG.Continuum.HanBulk
