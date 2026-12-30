import LQG.SpinFoam.FiniteAngularCostClassifier
import LQG.SpinFoam.FirstAnchorHaarBound

/-! A global mismatch estimate off any open collection of neighborhoods of
the two signed Regge frame orbits. Bounded SL₂(C) frames form a compact set
in their actual matrix topology. Near infinity, compactification of the
column conditions already prevents escape. No putative stationary point is
removed by an assumption on cutoff support. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Complex Matrix GroupHessian Finset Set Benchmark
noncomputable section
def reggeFrames:Set (Fin 4→Frame):={G|
   (∀a,Signed (first G a) (centre frames a)) ∨ (∀a,Signed (first G a) (parityFrame (centre frames a)))}
theorem entries_cont:Continuous entries:=continuous_subtypeVal
theorem normalize_cont:Continuous normalized:=by
  unfold normalized
  refine ((Complex.continuous_ofReal.comp entries_cont.norm).inv₀ ?_).smul entries_cont
  intro X;exact ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (entries_nz X))
def groupCost(G:Fin 4→Frame):ℝ:=cost (corner data) (drawing (first G))
theorem groupCost_cont:Continuous groupCost:=by
  apply (cont_cost (corner data)).comp;apply continuous_pi
  intro i;change Continuous (fun G:Fin 4→Frame=>normalized (first G i.succ))
  simp only [firstFree];exact normalize_cont.comp (continuous_apply i)
def nodebox(B:ℝ):Set Frame:=entries ⁻¹' Metric.closedBall (0:Raw) B
theorem nodebox_compact(B:ℝ):IsCompact (nodebox B):=by
  have H:Topology.IsClosedEmbedding entries:=Matrix.SpecialLinearGroup.isClosedEmbedding_val
  exact H.isCompact_preimage (isCompact_closedBall _ _)
def groupbox(B:ℝ):Set (Fin 4→Frame):=univ.pi (fun _=>nodebox B)
theorem groupbox_compact(B:ℝ):IsCompact (groupbox B):=isCompact_univ_pi (fun _=>nodebox_compact B)
theorem groupbox_or_far(B:ℝ)(G:Fin 4→Frame):
    G∈groupbox B ∨ ∃i:Fin 4, B ≤ ‖entries (first G i.succ)‖:=by
  by_cases far:∃i:Fin 4, B ≤ ‖entries (G i)‖
  · right;simpa only [firstFree] using far
  · left;intro i _;change dist (entries (G i)) 0 ≤ B
    rw [dist_zero_right];exact le_of_lt (lt_of_not_ge (fun hi=>far ⟨i,hi⟩))
theorem cost_select(D:VertexDatum)(X:Tet→Frame)(base:X 0=1){d:ℝ}(dp:0<d)(c:d ≤ cost (corner D) (drawing X)):
    ∃e:Face,d/50 < columnMis (X e.1.1) (X e.1.2) (D.front e) (antipode (D.back e)):=by
  by_contra! no
  have bd(a b:Tet)(l:a<b):pairLoss (corner D) (drawing X) a b ≤ d/50:=by
    rw [true_dis D X base (fun _=>chart 0) a b l];apply no
  have bound:cost (corner D) (drawing X) ≤ ∑_a:Tet,∑_b:Tet,d/50:=by
    apply sum_le_sum;intro a _;apply sum_le_sum;intro b _
    change (if a=b then 0 else pairLoss _ _ a b) ≤ _
    split
    · positivity
    · rename_i n;rcases lt_or_gt_of_ne n with l|l
      · exact bd a b l
      · rw [loss_symm];exact bd b a l
  simp [Tet] at bound;linarith
theorem all_off_regge(U:Set (Fin 4→Frame))(uo:IsOpen U)(all:reggeFrames ⊆ U):
    ∃ε:ℝ,0<ε ∧ ∀G∉U, ∃e:Face, ε ≤ columnMis (first G e.1.1) (first G e.1.2) (data.front e) (antipode (data.back e)):=by
  obtain ⟨d,B,dp,_,edge⟩:=benchmark_exterior
  let K:=groupbox B ∩ Uᶜ
  have compact:IsCompact K:=(groupbox_compact B).inter_right uo.isClosed_compl
  have inner:∃c:ℝ,0<c ∧ ∀G∈K,c ≤ groupCost G:=by
    by_cases ne:K.Nonempty
    · obtain ⟨G,hG,best⟩:=compact.exists_isMinOn ne groupCost_cont.continuousOn
      refine ⟨groupCost G,lt_of_le_of_ne (nonneg_cost ..) ?_,fun _ h=>best h⟩
      intro z;exact hG.2 (all (zero_benchmark_finite (first0 G) z.symm))
    · exact ⟨1,zero_lt_one,fun G h=>False.elim (ne ⟨G,h⟩)⟩
  obtain ⟨c,cp,inner⟩:=inner
  refine ⟨min c d/50,by positivity,?_⟩
  intro G out
  have low:min c d ≤ groupCost G:=by
    rcases groupbox_or_far B G with yes|yes
    · exact (min_le_left ..).trans (inner G ⟨yes,out⟩)
    · exact (min_le_right ..).trans (edge (first G) yes)
  obtain ⟨e,mis⟩:=cost_select data (first G) (first0 G) (lt_min cp dp) low
  exact ⟨e,mis.le⟩
#print axioms all_off_regge
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
