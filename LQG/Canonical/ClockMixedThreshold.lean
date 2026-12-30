import LQG.Canonical.ClockPositiveSector
/-! At the admissible incidence six even the parent-generated part changes
sign. In a concrete parameter window exactly one of its FOUR coupled
levels is negative (distinct from counting negative bare child levels). -/
namespace LQG.Canonical.ChildOpen.InputData
noncomputable section
open Finset
def positivePairCost(p:InputData):ℝ:=mass 0/p.pole 0+mass 1/p.pole 1
theorem middle_root_positive (p:InputData) (hg:p.κ₁≠0)
    (d0:0<p.pole 0) (d1:0<p.pole 1) (gap:p.κ₁^2*p.positivePairCost<p.old)
    (x:ℝ) (left:p.pole 2<x) (hx:p.secular x=0):0<x:=by
  by_contra! xn
  have le(k:Fin 3) (d:0<p.pole k):p.weight k/(p.pole k-x)≤p.weight k/p.pole k:=by
    exact (div_le_div_iff₀ (sub_pos.mpr (lt_of_le_of_lt xn d)) d).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (p.weight_pos hg k).le)
  have u0:=le 0 d0;have u1:=le 1 d1
  have right:0<p.weight 2/(x-p.pole 2):=div_pos (p.weight_pos hg 2) (sub_pos.mpr left)
  have minus(k:Fin 3):p.weight k/(x-p.pole k)= -(p.weight k/(p.pole k-x)):=by
    rw [←div_neg,neg_sub]
  have hpair:p.weight 0/p.pole 0+p.weight 1/p.pole 1=p.κ₁^2*p.positivePairCost:=by
    unfold weight positivePairCost;ring
  simp only [secular,Fin.sum_univ_three,minus 0,minus 1] at hx
  linarith
def incidenceSix(β g a b:ℝ):InputData:=⟨β,g,a,b,6,6⟩
theorem mixed_poles(β g a b:ℝ)(hb:0<b):
    let p:=incidenceSix β g a b
    0<p.pole 0 ∧ 0<p.pole 1 ∧ p.pole 2<0:=by
  intro p
  have sc:0<scale β b:=by unfold scale SpecialLoop.rweight;positivity
  exact ⟨mul_pos sc ((level_sign 6 (by decide) 0).1.mpr (by decide)),
    mul_pos sc ((level_sign 6 (by decide) 1).1.mpr (by decide)),
    mul_neg_of_pos_of_neg sc ((level_sign 6 (by decide) 2).2.mpr (by decide))⟩
theorem mixed_example (β a b:ℝ) (ha:0<a) (hb:0<b):
    ∃g:ℝ,0<g ∧ ∃r:(incidenceSix β g a b).Roots,
      r.value 0<(incidenceSix β g a b).pole 2 ∧ r.value 0<0 ∧
      (∀i:Fin 4,i≠0→0<r.value i) ∧ 0<(incidenceSix β g a b).old:=by
  let base:=incidenceSix β 0 a b
  have ho:0<base.old:=by
    have hp:=((WedgeDynamics.incidence_sign 6 (by decide)).1.mpr (by decide))
    change 0<2*(SpecialLoop.rweight β a*WedgeDynamics.coefficient 6)
    exact mul_pos (by norm_num) (mul_pos (by unfold SpecialLoop.rweight;positivity) hp)
  obtain ⟨h0,h1,h2⟩:=mixed_poles β 0 a b hb
  have hs:0<base.positivePairCost:=by
    apply add_pos
    · exact div_pos (by norm_num [mass]) h0
    · exact div_pos (by norm_num [mass]) h1
  let g:=Real.sqrt (base.old/(2*base.positivePairCost))
  have hg:0<g:=Real.sqrt_pos.mpr (div_pos ho (by positivity))
  let p:=incidenceSix β g a b
  obtain ⟨x,⟨s0,s1,s2,s3,s4,s5⟩,off,root⟩:=p.four_roots hg.ne' (by norm_num [p,incidenceSix]) hb
  have mono:StrictMono x:=Fin.strictMono_iff_lt_succ.mpr (fun i=>by fin_cases i <;>dsimp <;>linarith)
  let r:p.Roots:=⟨x,mono,off,root⟩
  have rg:g^2*base.positivePairCost=base.old/2:=by
    rw [show g^2=base.old/(2*base.positivePairCost) from Real.sq_sqrt (by positivity)]
    field_simp [hs.ne']
  have gap:p.κ₁^2*p.positivePairCost<p.old:=by
    change g^2*base.positivePairCost<base.old
    linarith only [rg,ho]
  have xp:0<x 1:=middle_root_positive p hg.ne' h0 h1 gap _ s1 (root 1)
  refine ⟨g,hg,r,s0,s0.trans h2,?_,ho⟩
  intro i hi
  have ii : (1 : Fin 4) ≤ i := by fin_cases i <;> first | contradiction | decide
  exact xp.trans_le (mono.monotone ii)
#print axioms middle_root_positive
#print axioms mixed_example
end
end LQG.Canonical.ChildOpen.InputData
