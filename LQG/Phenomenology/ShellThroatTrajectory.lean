import LQG.Phenomenology.ShellOrientedBranches
import Mathlib.Analysis.ODE.ExistUnique

/-! # A constructed outgoing dust solution with a free throat coefficient
A local proper-time orbit is built by Picard–Lindelöf, in y rather than
the singular x chart. For M=2, R=1, dust constant C=1, the outgoing
solution obeys the positive-root junction and has normalized quadratic
coefficient 1, rather than the 1/2 given by (29). This is a local
one-sided counterexample; smooth two-sided positive orientation is
not assumed or inferred. -/
namespace LQG.Phenomenology.ShellJunction
open Real Set Filter
open scoped Topology
noncomputable section

theorem dustB_at (C:ℝ):dustB C 0=C:=by simp [dustB,primitive]

theorem regular_field (M R C:ℝ) (hR:0<R) (hm:R<M):
    ContDiffAt ℝ 1 (regularSpeed M R (dustB C)) 0:=by
  have hB:ContDiffAt ℝ 1 (dustB C) 0:=by unfold dustB primitive;fun_prop (disch:=norm_num)
  have hX:ContDiffAt ℝ 1 (radius R) 0:=by unfold radius;fun_prop (disch:=norm_num)
  have hL:ContDiffAt ℝ 1 (fun y=>lapse M (radius R y)) 0:=by
    unfold lapse;fun_prop (disch:=simpa [radius] using hR.ne')
  have hp:(0:ℝ)<(dustB C 0)^2-lapse M (radius R 0):=by
    simp [dustB_at,lapse,radius];have h:= (one_lt_div hR).mpr hm;nlinarith [sq_nonneg C]
  unfold regularSpeed;fun_prop (disch:=first | exact hp.ne' | positivity)

theorem derivative_junction {M R C t:ℝ} {Y:ℝ→ℝ} (hR:0<R) (hm:R<M) (hC:0≤C)
    (hy:Y t∈Ioo 0 1) (hY:HasDerivAt Y (regularSpeed M R (dustB C) (Y t)) t):
    ∃u>0,HasDerivAt (fun s=>radius R (Y s)) u t ∧
       positiveRoot M R (radius R (Y t)) u
        (sigmaFrom R (dustProfile (fun z=>C+primitive z) (Y t))):=by
  let y:=Y t; let B:=dustB C y
  have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0<1+y by linarith [hy.1])]
  obtain ⟨hJ,hX,hD⟩:=coordinate R y hR hy.1 hy.2
  obtain ⟨u,hu,hphys⟩:=dust_expanding M R C y hm hR hC hy.1 hy.2
  have hq:=((oriented_friedmann_iff ..).mp hphys).2
  rw [alpha_physical _ _ _ hR,dust_alpha _ _ hy.1 hy.2,hJ] at hq
  have hh:u^2=y^2*(B^2-lapse M (radius R y)):=by dsimp [B];rw [hq];ring
  have hgap:0<B^2-lapse M (radius R y):=by
    by_contra! hn;have hh':=mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hn;rw [←hh] at hh';exact (sq_pos_of_pos hu).not_ge hh'
  have hroot:u=y*sqrt (B^2-lapse M (radius R y)):=by
    calc
      _=sqrt (u^2):=(sqrt_sq hu.le).symm
      _=_:=by rw [hh,sqrt_mul (sq_nonneg _),sqrt_sq hy.1.le]
  refine ⟨u,hu,?_,hphys⟩
  have hchain:=hD.comp t hY
  convert hchain using 1 <;> try rfl
  rw [hroot];change y*sqrt (B^2-lapse M (radius R y))= (2*R*y/(1-y^2)^2)*((1-y^2)^2/(2*R)*sqrt (B^2-lapse M (radius R y)))
  field_simp [hR.ne',hd.ne']

theorem dust_throat_exists (M R C:ℝ) (hR:0<R) (hm:R<M) (hC:0≤C):
    ∃Y:ℝ→ℝ,Y 0=0 ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ),∃u>0,HasDerivAt (fun s=>radius R (Y s)) u t ∧
       positiveRoot M R (radius R (Y t)) u
        (sigmaFrom R (dustProfile (fun z=>C+primitive z) (Y t)))) ∧
      Tendsto (fun t:ℝ=>2*(radius R (Y t)-R)/(R*t^2)) (𝓝[>] 0)
        (𝓝 ((C^2-1+M/R)/(2*R^2))):=by
  obtain ⟨Y,h0,ε,hε,hY⟩:=(regular_field M R C hR hm).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h0I:(0:ℝ)∈Ioo (0-ε) (0+ε):=⟨by linarith,by linarith⟩
  have hD:=hY 0 h0I;rw [h0] at hD
  have hl:=throat_expansion M R C hR hm _ Y (dustB_at C) h0 hD
  refine ⟨Y,h0,?_,hl.mono_left (nhdsGT_le_nhdsNE _)⟩
  have hpos:0<regularSpeed M R (dustB C) 0:=by
    simp [regularSpeed,dustB_at,radius,lapse]
    have hh:0<C^2-(1-M/R):=by have:= (one_lt_div hR).mpr hm;nlinarith [sq_nonneg C]
    positivity
  have hr:Tendsto (fun t:ℝ=>Y t/t) (𝓝[>] 0) (𝓝 (regularSpeed M R (dustB C) 0)):=by
    simpa [h0,div_eq_mul_inv,mul_comm] using hD.tendsto_slope_zero_right
  have hy1:(∀ᶠ t in 𝓝 (0:ℝ),Y t<1):=hD.continuousAt.tendsto.eventually (gt_mem_nhds (by rw [h0];norm_num))
  filter_upwards [hr.eventually (lt_mem_nhds hpos),self_mem_nhdsWithin,hy1.filter_mono nhdsWithin_le_nhds,
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))) (isOpen_Ioo.mem_nhds h0I)] with t ht ht0 ht1 htI
  have ht0':0<t:=ht0
  exact derivative_junction hR hm hC ⟨(div_pos_iff_of_pos_right ht0').mp ht,ht1⟩ (hY t htI)

theorem specific_counterexample:
    ∃Y:ℝ→ℝ,Y 0=0 ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ),∃u>0,HasDerivAt (fun s=>radius 1 (Y s)) u t ∧
       positiveRoot 2 1 (radius 1 (Y t)) u
        (sigmaFrom 1 (dustProfile (fun z=>1+primitive z) (Y t)))) ∧
      Tendsto (fun t:ℝ=>2*(radius 1 (Y t)-1)/t^2) (𝓝[>] 0) (𝓝 1):=by
  simpa using dust_throat_exists 2 1 1 (by norm_num) (by norm_num) (by norm_num)

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.specific_counterexample
