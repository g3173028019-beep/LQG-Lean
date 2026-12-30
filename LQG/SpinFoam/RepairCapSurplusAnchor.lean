import LQG.SpinFoam.RepairMatchingAnchor

namespace LQG.SpinFoam.RepairMatchingAnchor
open Finset Real FiniteJSmallRadialComplement
noncomputable section
set_option maxHeartbeats 800000

def capSurplus (h:Flag → ℝ)(w:PhysicalEdge → ℝ)(t:Flag):ℝ :=
  (∑e∈sideSet t,Real.log (w e))-Real.log (h t)+Real.log 3

def totalSurplus (h:Flag → ℝ)(w:PhysicalEdge → ℝ):ℝ :=
  ∑t∈flagSet,capSurplus h w t

lemma surplus_ge_low (h:Flag → ℝ)(w:PhysicalEdge → ℝ)(t:Flag)(ht:t∈flagSet)
    (hp:Polygon h w)(hpos:0<h t)(hw:∀e∈edges.toFinset,1≤w e)
    (e:PhysicalEdge)(he:e∈sideSet t)(hd:∀f∈sideSet t,w f≤w e) :
    (∑f∈(sideSet t).erase e,Real.log (w f))≤capSurplus h w t := by
  have h1 : h t≤3*w e := (hp t ht).1.trans (by
    simpa [each_flag_three t ht] using (sum_le_sum hd))
  have hwe:0<w e:=zero_lt_one.trans_le (hw e (mem_filter.mp he).1)
  have hL:=Real.log_le_log hpos h1
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hwe.ne'] at hL
  have hs:=sum_erase_add (sideSet t) (fun f=>Real.log (w f)) he
  unfold capSurplus
  linarith

lemma surplus_nonnegative (h:Flag → ℝ)(w:PhysicalEdge → ℝ)(dom:Flag → PhysicalEdge)
    (hp:Polygon h w)(hpos:∀t∈flagSet,0<h t)(hw:∀e∈edges.toFinset,1≤w e)
    (htop:∀t∈flagSet,dom t∈sideSet t ∧ ∀f∈sideSet t,w f≤w (dom t)):
    ∀t∈flagSet,0≤capSurplus h w t := by
  intro t ht
  apply (sum_nonneg (s:=(sideSet t).erase (dom t))
    (fun f hf=>Real.log_nonneg (hw f (mem_filter.mp (mem_erase.mp hf).2).1))).trans
  exact surplus_ge_low h w t ht hp (hpos t ht) hw _ (htop t ht).1 (htop t ht).2

def lowPool(dom:Flag → PhysicalEdge):Finset (Flag×PhysicalEdge) :=
  (flagSet ×ˢ edges.toFinset).filter (fun p=>p.2∈sideSet p.1 ∧ p.2≠dom p.1)

lemma lowPool_nonempty (w:PhysicalEdge → ℝ)(dom:Flag → PhysicalEdge)(htop:∀t∈flagSet,dom t∈sideSet t ∧
    ∀f∈sideSet t,w f≤w (dom t)): (lowPool dom).Nonempty := by
  have ht:flagSet.Nonempty:=by decide +kernel
  obtain ⟨t,ht⟩:=ht
  have he:((sideSet t).erase (dom t)).Nonempty:=card_pos.mp
    (by rw [card_erase_of_mem (htop t ht).1,each_flag_three t ht];decide)
  obtain ⟨e,he⟩:=he
  have hm:=mem_erase.mp he
  refine ⟨(t,e),mem_filter.mpr ⟨mem_product.mpr ⟨ht,(mem_filter.mp hm.2).1⟩,hm.2,hm.1⟩⟩

/-- All original physical nonnominal ordinary logs are dominated
by twice the actual positive summed cap surplus up to the fixed
family constants. The high-side complement is not omitted. -/
theorem cap_surplus_controls_nonnominal (h:Flag → ℝ)(w:PhysicalEdge → ℝ)(dom:Flag → PhysicalEdge)
    (J η A:ℝ)(hJ:0<J)(hη:0<η)(hA:1≤A)(hη1:η≤1)
    (hp:Polygon h w)(hpos:∀t∈flagSet,0<h t)(hw:∀e∈edges.toFinset,1≤w e)
    (htop:∀t∈flagSet,dom t∈sideSet t ∧ ∀f∈sideSet t,w f≤w (dom t))
    (hbig:∀t∈flagSet,3*(η*J)<h t)
    (hupper:∀t∈flagSet,h t≤A*J)
    (hsep:∀e∈edges.toFinset, e∉equalityGraph.toFinset  → 
      ∀t∈flagSet,∀u∈flagSet,t≠u → carries e t=true → carries e u=true → 4*(η*J)< |h t-h u|)
    (e:PhysicalEdge)(he:e∈edges.toFinset)(hn:e∉designatedSet) :
    Real.log (w e)≤2*totalSurplus h w+Real.log A-Real.log η := by
  classical
  have qn:=surplus_nonnegative h w dom hp hpos hw htop
  have qtotal:0≤totalSurplus h w:=sum_nonneg qn
  have qle(t:Flag)(ht:t∈flagSet):capSurplus h w t≤totalSurplus h w :=
    single_le_sum qn ht
  obtain ⟨p,hp0,hpmax⟩:=exists_max_image (lowPool dom) (fun p=>w p.2)
    (lowPool_nonempty w dom htop)
  obtain ⟨hp1,hp2⟩:=mem_filter.mp hp0
  have pt: p.1∈flagSet:=(mem_product.mp hp1).1
  have pe: p.2∈edges.toFinset:=(mem_product.mp hp1).2
  have hSp:0<w p.2:=zero_lt_one.trans_le (hw _ pe)
  have hS:Real.log (w p.2)≤totalSurplus h w := by
    have hs:p.2∈(sideSet p.1).erase (dom p.1):=mem_erase.mpr ⟨hp2.2,hp2.1⟩
    calc
      _≤∑f∈(sideSet p.1).erase (dom p.1),Real.log (w f):=
        single_le_sum (fun f hf=>Real.log_nonneg (hw f (mem_filter.mp (mem_erase.mp hf).2).1)) hs
      _≤capSurplus h w p.1:=surplus_ge_low h w _ pt hp (hpos _ pt) hw _
        (htop _ pt).1 (htop _ pt).2
      _≤_:=qle _ pt
  by_cases hsmall: w p.2≤η*J
  · -- Use the actual max of all lows, not the larger macroscopic threshold.
    have hlo:∀t∈flagSet,∀f∈sideSet t,f≠dom t → w f≤w p.2:=by
      intro t ht f hf hne
      have hm:(t,f)∈lowPool dom := mem_filter.mpr
        ⟨mem_product.mpr ⟨ht,(mem_filter.mp hf).1⟩,hf,hne⟩
      exact hpmax _ hm
    have hnom:=nonnominal_low h w dom (w p.2) hp htop hlo
      (fun t ht=>lt_of_le_of_lt (by linarith : 3*w p.2≤3*(η*J)) (hbig t ht))
      (fun e he hne t ht u hu htu hc hd=>lt_of_le_of_lt (by linarith : 4*w p.2≤4*(η*J))
        (hsep e he hne t ht u hu htu hc hd)) e he hn
    have hz:= (Real.log_le_log (zero_lt_one.trans_le (hw e he)) hnom).trans hS
    linarith [Real.log_nonneg hA,Real.log_nonpos hη.le hη1]
  · have hJlog:Real.log J≤Real.log (w p.2)-Real.log η:=by
      have hh:=Real.log_le_log (mul_pos hη hJ) (le_of_not_ge hsmall)
      rw [Real.log_mul hη.ne' hJ.ne'] at hh
      linarith
    have hne:(flagSet.filter (fun t=>carries e t)).Nonempty:=card_pos.mp
      (by rw [each_edge_two e he];decide)
    obtain ⟨t,ht⟩:=hne
    obtain ⟨ht',hc⟩:=mem_filter.mp ht
    have hmem:e∈sideSet t:=mem_filter.mpr ⟨he,hc⟩
    have hx:Real.log (w e)≤∑f∈sideSet t,Real.log (w f):=
      single_le_sum (fun f hf=>Real.log_nonneg (hw f (mem_filter.mp hf).1)) hmem
    have hL:=Real.log_le_log (hpos t ht') (hupper t ht')
    rw [Real.log_mul (by linarith : A≠0) hJ.ne'] at hL
    have hd:Real.log (w e)≤capSurplus h w t+Real.log A+Real.log J:=by
      unfold capSurplus
      linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤3)]
    linarith [qle t ht']

#print axioms cap_surplus_controls_nonnominal
end
end LQG.SpinFoam.RepairMatchingAnchor
