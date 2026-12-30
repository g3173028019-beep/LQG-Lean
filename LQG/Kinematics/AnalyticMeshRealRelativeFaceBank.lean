import LQG.Kinematics.AnalyticMeshPhysicalObserverBank
import LQG.Kinematics.AnalyticMeshCoarseObserverAnchors
import LQG.Kinematics.AnalyticMeshRealPlatePhysicalCross
/-! Physical finite marginal for stable fluctuation against a frozen
observer of any other resolution. The spectators are genuine elementary
subedges in the old grid, hence determine all of its original links. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open CommonGrid (Box Edge pieces cell word)
open CommonGrid.Observer (good pivot relative)
open SpatialPW (travel_code)
open GeneralAnalyticAL (quat_injective)
open WilsonMatrix.HiddenLink (quaternion)
attribute [local instance] Classical.propDecidable Classical.decEq
abbrev Good (n m:ℕ):={f:Grid.Faces n//good m f}
def old (n m:ℕ):Finset Edge:=Finset.univ.biUnion (fun e:Grid.Edges m=>((pieces n e).map Prod.fst).toFinset)
theorem old_iff {n m:ℕ}{e:Edge}:e∈old n m ↔ ∃s:Grid.Edges m,e∈(pieces n s).map Prod.fst:=by simp [old]
def wholeBank (n m:ℕ)(hp:0<m):Finset Edge:=insert (.h 0 0) ((old n m)∪Finset.univ.biUnion
 (fun f:Grid.Faces n=>((word (cell m hp f)).map Prod.fst).toFinset))
theorem inFace {n m:ℕ}(hm:0<m)(f:Grid.Faces n):contained (fun e=>e∈wholeBank n m hm) (word (cell m hm f)):=by
 intro e he;apply Finset.mem_insert_of_mem;apply Finset.mem_union_right;exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,List.mem_toFinset.mpr he⟩
theorem inOld {n m:ℕ}(hm:0<m){e:Edge}(v:e∈old n m):e∈wholeBank n m hm:=
 Finset.mem_insert_of_mem (Finset.mem_union_left _ v)
def tag (n m:ℕ)(hm:0<m)(e:Edge):wholeBank n m hm:=
 if k:e∈wholeBank n m hm then ⟨e,k⟩ else ⟨.h 0 0,Finset.mem_insert_self ..⟩
theorem onTag {n m:ℕ}{hm:0<m}{e:Edge}(ok:e∈wholeBank n m hm):(tag n m hm e).val=e:=by simp [tag,ok]
def pick {n m:ℕ}(hm:0<m):Good n m ⊕ (old n m)→wholeBank n m hm
 | .inl f=>tag n m hm (pivot m f.val) | .inr e=>tag n m hm e.val
theorem inject {n m:ℕ}(hm:0<m):Function.Injective (pick (n:=n) hm):=by
 have mem (f:Good n m):pivot m f.val∈wholeBank n m hm:=inFace hm _ _ (CommonGrid.Observer.used hm _)
 have different (f:Good n m)(b:old n m):pivot m f.val≠b.val:=by
   obtain ⟨e,used⟩:=old_iff.mp b.property
   exact fun eq=>CommonGrid.Observer.free_old _ f.property e (eq ▸ used)
 rintro (f|a) (g|b) eq <;> have same:=congrArg Subtype.val eq
 · change (tag n m hm (pivot m f.val)).val=(tag n m hm (pivot m g.val)).val at same
   rw [onTag (mem f),onTag (mem g)] at same
   have q:=CommonGrid.Observer.used hm g.val;rw [←same] at q
   have r:=CommonGrid.Observer.used hm f.val;rw [same] at r
   rcases CommonGrid.Observer.triangle hm f.val g.val q with e|a
   · exact congrArg Sum.inl (Subtype.ext e)
   rcases CommonGrid.Observer.triangle hm g.val f.val r with e|b
   · exact congrArg Sum.inl (Subtype.ext e.symm)
   omega
 · exact False.elim (different f b (by simpa [pick,onTag (mem f),onTag (inOld hm b.property)] using same))
 · exact False.elim (different g a (by simpa [pick,onTag (mem g),onTag (inOld hm a.property)] using same.symm))
 · exact congrArg Sum.inr (Subtype.ext (by simpa [pick,onTag (inOld hm a.property),onTag (inOld hm b.property)] using same))
def output {n m:ℕ}(hm:0<m)(a:wholeBank n m hm→SU2):(Good n m→SU2)×(old n m→SU2):=
 ((fun f=>travel (a∘tag n m hm) (word (cell m hm f.val))),fun b=>a (tag n m hm b.val))
theorem bank_law {n m:ℕ}(hm:0<m):
 MeasurePreserving (output (n:=n) hm) (graphHaar (wholeBank n m hm)) ((graphHaar (Good n m)).prod (graphHaar (old n m))):=by
 let xs:=((Finset.univ:Finset (Grid.Faces n)).filter (good m)).toList
 have onf {f:Grid.Faces n}:f∈xs ↔ good m f:=by simp [xs]
 obtain ⟨p,v⟩:=relative hm xs (Finset.nodup_toList _) (fun f z=>onf.mp z)
 let τ:=tag n m hm;let cuts:=p.map (Cut.rename τ)
 have sup (c)(mem:c∈p):contained (fun e=>e∈wholeBank n m hm) c.boundary:=by rw [v.actual c mem];exact inFace hm _
 have safe:ShellOK cuts:=rename_shell (loc:=Subtype.val) (fun e h=>onTag h) p v.shell sup
 let sel:=fun a:wholeBank n m hm→SU2 =>fun k:Good n m ⊕ (old n m)=>a (pick hm k)
 have mp:MeasurePreserving sel (graphHaar (wholeBank n m hm)) (graphHaar (Good n m ⊕ (old n m))):=
   FaceLaw.coordinates _ (inject hm)
 let D:=MeasurableEquiv.sumPiEquivProdPi (fun _:Good n m ⊕ (old n m)=>SU2)
 have d:MeasurePreserving D (graphHaar (Good n m ⊕ (old n m))) ((graphHaar (Good n m)).prod (graphHaar (old n m))):=
   measurePreserving_sumPiEquivProdPi (fun _=>H)
 have same:output (n:=n) hm=D∘sel∘FaceLaw.whole cuts:=by
   funext a;apply Prod.ext
   · funext f;obtain ⟨c,mem,name⟩:=List.mem_map.mp (v.chosen.mem_iff.mpr (onf.mpr f.property))
     have h:=FaceLaw.original cuts safe a (c.rename τ) (List.mem_map.mpr ⟨c,mem,rfl⟩)
     change travel (a∘τ) (word (cell m hm f.val))=FaceLaw.whole cuts a (τ (pivot m f.val))
     rw [←name,←v.slot c mem,←v.actual c mem];rw [h,Cut.rename_boundary]
     simp [travel,renameWord,List.map_map,Function.comp_def]
   · funext b;change a (τ b.val)=FaceLaw.whole cuts a (τ b.val)
     apply (FaceLaw.untouched cuts a _ _).symm;intro q h eq
     obtain ⟨c,inside,rfl⟩:=List.mem_map.mp h
     have ib:=inOld hm b.property;have ic:=sup c inside _ c.has_pivot
     have same:b.val=c.pivot:=by simpa only [Cut.rename,τ,onTag ib,onTag ic] using congrArg Subtype.val eq
     obtain ⟨e,eHit⟩:=old_iff.mp b.property
     rw [same,v.slot c inside] at eHit;exact CommonGrid.Observer.free_old c.face (v.goodSlot c inside) e eHit
 rw [same];exact d.comp (mp.comp (FaceLaw.whole_law cuts safe))
#print axioms bank_law
end LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
