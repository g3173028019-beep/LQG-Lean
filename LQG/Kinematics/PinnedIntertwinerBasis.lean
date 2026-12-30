import LQG.Kinematics.PinnedModeDetection
/-! Actual global Gauss Hilbert basis: each positive edge-spin placement
is counted only once, with exactly its finite intertwiner multiplicity.
In particular, this is not a dense but redundantly indexed union of
arbitrary adapted graph bases. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Pin
open PL MeasureTheory Spin Block
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def embedG (J:Finset Flag):(graph J).gaussSpace→ₗᵢ[ℂ]SpinChart.fixed where
  toFun v:=⟨cylinder J v.val,(fixed_iff J v.val).mpr v.property⟩
  map_add' a b:=Subtype.ext (map_add (cylinder J) a.val b.val)
  map_smul' z a:=Subtype.ext (map_smul (cylinder J) z a.val)
  norm_map' a:=(cylinder J).norm_map _
abbrev mult (n:Color):=Multiplet (graph n.support) (levels n)
abbrev LabelG:=(n:Color)×mult n
def ket (k:LabelG):SpinChart.fixed:=embedG k.1.support (network (graph k.1.support) ⟨levels k.1,k.2⟩)
private theorem projected_orth {n m:Color} (ne:n≠m) (p:Mag n) (q:Mag m):
    inner ℂ (embedG n.support (projected (graph n.support) (levels n) p)) (embedG m.support (projected (graph m.support) (levels m) q))=0:=by
  change inner ℂ (cylinder _ (projected ..).val) (cylinder _ (projected ..).val)=_
  simp only [projected_expansion,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  have e (i:Mag n) (j:Mag m): inner ℂ (cylinder n.support (mode (levels n) i)) (cylinder m.support (mode (levels m) j))=0:=different ne i j
  simp only [e,mul_zero,Finset.sum_const_zero]
theorem cross_sector {n m:Color} (ne:n≠m) (x:sector (graph n.support) (levels n)) (y:sector (graph m.support) (levels m)):
    inner ℂ (embedG _ x.val) (embedG _ y.val)=0:=by
  have left (z:(graph n.support).gaussSpace) (hz:z∈sector (graph n.support) (levels n)) (q:Mag m):
      inner ℂ (embedG _ z) (embedG _ (projected (graph m.support) (levels m) q))=0:=by
    induction hz using Submodule.span_induction with
    | mem w h=>obtain ⟨p,rfl⟩:=h;exact projected_orth ne p q
    | zero=>simp
    | add a b _ _ h j=>simp [map_add,inner_add_left,h,j]
    | smul c a _ h=>simp [map_smul,inner_smul_left,h];exact Or.inr h
  have right (z:(graph m.support).gaussSpace) (hz:z∈sector (graph m.support) (levels m)):inner ℂ (embedG _ x.val) (embedG _ z)=0:=by
    induction hz using Submodule.span_induction with
    | mem w h=>obtain ⟨q,rfl⟩:=h;exact left _ x.property q
    | zero=>simp
    | add a b _ _ h j=>simp [map_add,inner_add_right,h,j]
    | smul c a _ h=>simp [map_smul,inner_smul_right,h];exact Or.inr h
  exact right y.val y.property
theorem orth:Orthonormal ℂ ket:=by
  rw [orthonormal_iff_ite];rintro ⟨n,i⟩ ⟨m,j⟩
  by_cases eq:n=m
  · subst m;change inner ℂ (embedG _ _) (embedG _ _)=_
    rw [(embedG n.support).inner_map_map,orthonormal_iff_ite.mp (networks_orthonormal (graph n.support))];simp
  · rw [ite_eq_right (show (⟨n,i⟩:LabelG)≠⟨m,j⟩ from fun h=>eq (congrArg Sigma.fst h))]
    exact cross_sector eq (frame _ _ i) (frame _ _ j)
theorem total:(Submodule.span ℂ (Set.range ket)).topologicalClosure=⊤:=by
  letI:CompleteSpace SpinChart.fixed:=SpinChart.fixed_closed.completeSpace_coe
  let K:=Submodule.span ℂ (Set.range ket)
  apply K.topologicalClosure_eq_top_iff.mpr;apply bot_unique;intro u hu
  have every (n:Color) (x:sector (graph n.support) (levels n)):embedG n.support x.val∈K:=by
    have comb:(∑i,(frame _ _).repr x i • embedG n.support (frame _ _ i).val)=embedG n.support x.val:=by
      have e:=congrArg (fun w:sector (graph n.support) (levels n)=>embedG n.support w.val) ((frame _ _).sum_repr x)
      simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul] using e
    rw [←comb];exact K.sum_mem (fun i _=>K.smul_mem _ (Submodule.subset_span ⟨⟨n,i⟩,rfl⟩))
  have dd: u.val=0:=detects u.val (fun n p=>by
    let J:=n.support;let Γ:=graph J;let t:=levels n;let v:Γ.gaussSpace:=⟨adj J u.val,adj_fixed J u⟩
    let x:sector Γ t:=⟨projected Γ t p,Submodule.subset_span ⟨p,rfl⟩⟩
    have h:inner ℂ (embedG J x.val) u=0:=(K.mem_orthogonal u).mp hu _ (every n x)
    change inner ℂ (cylinder J (projected Γ t p).val) u.val=0 at h
    rw [←adj_inner] at h
    change inner ℂ (projected Γ t p) v=0 at h
    rw [projected,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
    change inner ℂ (cylinder J (mode t p)) u.val=0;rw [←adj_inner];exact h)
  change u=0;exact Subtype.ext dd
def gaussBasis:HilbertBasis LabelG ℂ SpinChart.fixed:=
  letI:CompleteSpace SpinChart.fixed:=SpinChart.fixed_closed.completeSpace_coe
  HilbertBasis.mk orth (le_of_eq total.symm)
theorem parseval (v:SpinChart.fixed):∑'k:LabelG,‖inner ℂ (ket k) v‖^2=‖v‖^2:=by
  simpa only [gaussBasis,HilbertBasis.coe_mk] using gaussBasis.tsum_norm_inner_sq v
#print axioms orth
#print axioms total
#print axioms parseval
end LQG.Kinematics.Graph.Curved.Atlas.Pin

