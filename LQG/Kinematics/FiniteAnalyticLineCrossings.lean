import LQG.Kinematics.IntrinsicLinePartitions
/-! Distinct intrinsic analytic lines have only finitely many crossings
on compact arc windows. A local overlap is not double-counted as independent
Haar data: analytic continuation and a nontrivial parameter interval force
the two genuinely unparametrized carriers to be the same set. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines
open PL Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
theorem chart_inj (c:Carrier):Function.Injective (chart c).path:=Function.LeftInverse.injective (chart c).read
theorem continuation {c d:Carrier} {a:ℝ} (g:∀ᶠt in 𝓝 a,(chart c).path t∈d.val):c.val⊆d.val:=by
  let j:=chart c;let k:=chart d
  have fn:AnalyticOnNhd ℝ (fun t=>k.path (k.clock (j.path t))) univ:=
    k.analytic_path.comp (k.analytic_clock.comp j.analytic_path (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have eq:(fun t=>k.path (k.clock (j.path t)))=j.path:=
    fn.eq_of_eventuallyEq j.analytic_path (g.mono (fun _ h=>eval d h))
  rintro x hx;rw [carrier_range] at hx;obtain ⟨t,rfl⟩:=hx
  exact (congrFun eq t) ▸ path_in d _
theorem contains_equal {c d:Carrier} (inc:c.val⊆d.val):c=d:=by
  let j:=chart c;let k:=chart d;let f:=k.clock ∘ j.path
  have eq (t:ℝ):k.path (f t)=j.path t:=eval d (inc (path_in c t))
  have inj:Function.Injective f:=fun s t e=>chart_inj c ((eq s).symm.trans ((congrArg k.path e).trans (eq t)))
  have ct:Continuous f:=(continuousOn_univ.mp k.analytic_clock.continuousOn).comp (continuousOn_univ.mp j.analytic_path.continuousOn)
  have between (t:ℝ) (h:t∈uIcc (f 0) (f 1)):k.path t∈c.val:=by
    obtain ⟨v,_,rfl⟩:=intermediate_value_uIcc (f:=f) ct.continuousOn h
    rw [eq];exact path_in c v
  have neq:f 0≠f 1:=inj.ne zero_ne_one
  have lt:min (f 0) (f 1) < max (f 0) (f 1):=by
    rcases lt_or_gt_of_ne neq with h|h
    · simpa only [min_eq_left h.le,max_eq_right h.le] using h
    · simpa only [min_eq_right h.le,max_eq_left h.le] using h
  let m:=(min (f 0) (f 1)+max (f 0) (f 1))/2
  have win:Ioo (min (f 0) (f 1)) (max (f 0) (f 1))∈𝓝 m:=Ioo_mem_nhds (by dsimp [m];linarith) (by dsimp [m];linarith)
  exact Subtype.ext (Subset.antisymm inc (continuation (c:=d) (d:=c) (Filter.mem_of_superset win (fun t h=>between t ⟨h.1.le,h.2.le⟩))))
theorem compact_crossings {c d:Carrier} (ne:c≠d) (K:Set ℝ) (compact:IsCompact K):
    Set.Finite {t|t∈K ∧ (chart c).path t∈d.val}:=by
  let j:=chart c;let k:=chart d
  let lhs:=fun t:ℝ=>k.path (k.clock (j.path t))
  have an:AnalyticOnNhd ℝ lhs univ:=k.analytic_path.comp (k.analytic_clock.comp j.analytic_path (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have diff:∃i:Fin 3,(fun t=>lhs t i)≠(fun t=>j.path t i):=by
    by_contra! each;apply ne;apply contains_equal;apply continuation (a:=0)
    exact Eventually.of_forall (fun t=>(show lhs t=j.path t from funext (fun i=>congrFun (each i) t)) ▸ path_in d _)
  obtain ⟨i,hi⟩:=diff
  have a:AnalyticOnNhd ℝ (fun t=>lhs t i) univ:=fun t ht=>analyticAt_pi_iff.mp (an t ht) i
  have b:AnalyticOnNhd ℝ (fun t=>j.path t i) univ:=fun t ht=>analyticAt_pi_iff.mp (j.analytic_path t ht) i
  apply (Curved.analytic_coincidences a b hi compact).subset
  rintro t ⟨ht,hd⟩;exact ⟨ht,congrFun (eval d hd) i⟩
#print axioms contains_equal
#print axioms compact_crossings
end LQG.Kinematics.Graph.AnalyticLines
