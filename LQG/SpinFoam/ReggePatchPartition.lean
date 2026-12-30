import LQG.SpinFoam.SignedHaarPatch

/-! Finite separation of the actual 32 critical tuples, preserving
physical equivalence of the sixteen lifts of each chosen saddle. The
resulting sum of group-only windows equals one on a whole open
neighborhood of every critical tuple, not just at 32 points. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open Set Filter Function Finset
open scoped Topology
noncomputable section
abbrev GroupWindow := (Fin 4→Frame)→ℝ
def signedWindow (W:Bool→GroupWindow)(i:LiftIndex)(G:Fin 4→Frame):ℝ:=W i.1 (liftMap i.2 G)
def weightSum (W:Bool→GroupWindow)(G:Fin 4→Frame):ℝ:=∑i:LiftIndex,signedWindow W i G
theorem partition_tubes:
    ∃O:Bool→Set (Fin 4→Frame),(∀o,O o∈𝓝 (branchRef o)) ∧ ∀W:Bool→GroupWindow,(∀o,support (W o)⊆O o)→(∀o,W o=ᶠ[𝓝 (branchRef o)] 1)→
      ∃U:Set (Fin 4→Frame),IsOpen U ∧ reggeFrames⊆U ∧ ∀G∈U,weightSum W G=1:=by
  classical
  obtain ⟨V,op,dis⟩:=(finite_range centers).t2_separation
  let O:=fun o:Bool=>⋂b:Fin 4→Bool,liftMap b ⁻¹' V (centers (o,b))
  have centerO(o:Bool):O o∈𝓝 (branchRef o):=by
    apply iInter_mem.mpr;intro b
    exact ((op _).2.preimage (lift_cont b)).mem_nhds ((op (centers (o,b))).1)
  refine ⟨O,centerO,?_⟩;intro W ws unit
  let S:=fun i:LiftIndex=>signedWindow W i
  have sup(i:LiftIndex):support (S i)⊆V (centers i):=by
    intro G h;have H:=mem_iInter.mp (ws i.1 (show liftMap i.2 G∈support (W i.1) from h)) i.2
    change liftMap i.2 (liftMap i.2 G)∈V (centers (i.1,i.2)) at H;rwa [undo_lift] at H
  have equal(i:LiftIndex):weightSum W=ᶠ[𝓝 (centers i)] 1:=by
    have c:liftMap i.2 (centers i)=branchRef i.1:=undo_lift _ _
    have moving:Tendsto (liftMap i.2) (𝓝 (centers i)) (𝓝 (branchRef i.1)):=c ▸ (lift_cont _).continuousAt
    filter_upwards [moving.eventually (unit i.1), (op (centers i)).2.mem_nhds (op _).1] with G own near
    change ∑j:LiftIndex,S j G=1
    rw [sum_eq_single i];exact own
    · intro j _ neq;apply notMem_support.mp;intro h
      exact Set.disjoint_left.mp (dis (mem_range_self j) (mem_range_self i) (fun e=>neq (distinct_frames e))) (sup j h) near
    · simp
  refine ⟨interior {G|weightSum W G=1},isOpen_interior,?_,fun _ h=>interior_subset h⟩
  rw [centers_complete];rintro _ ⟨i,rfl⟩
  exact mem_interior_iff_mem_nhds.mpr (equal i)
#print axioms partition_tubes
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved
