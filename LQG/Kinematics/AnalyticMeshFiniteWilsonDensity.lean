import LQG.Kinematics.TreeWilsonOrbitDictionary
import LQG.Kinematics.GaugeDensity
/-! Pinned Mathlib: all continuous and all L² Gauss-invariant states,
not just polynomials in gauge-variant matrix entries, are approximated
by Wilson trace polynomials on every finite connected rooted graph. The
actual compact image of single/double/triple root-cycle traces is the
gauge quotient. No generic rank, smooth slice or simultaneous choice
of gauge representatives is required. -/
noncomputable section
namespace LQG.Kinematics.Graph.WilsonQuotientDensity
open Set Topology MeasureTheory WilsonMatrix
variable {V E:Type} {Γ:Graph V E}{r:V} (T:RootedTree Γ r)
abbrev Chord:Type:={e:E//¬T.chosen e}
inductive Reading (I:Type) | one (i:I) | two (i j:I) | three (i j k:I)
def raw (A:E→SU2):Reading (Chord T)→ℂ
 | .one i=>(chords T A i).val.trace
 | .two i j=>(chords T A i*chords T A j).val.trace
 | .three i j k=>(chords T A i*chords T A j*chords T A k).val.trace
private theorem walk_cont {x y:V}(p:Γ.Walk x y):Continuous (fun A:E→SU2=>p.eval A):=by
 induction p with
 | nil=>exact continuous_const
 | cons s p ih=>cases s with
   | fwd e=>exact (continuous_apply e).mul ih
   | bwd e=>exact (continuous_apply e).inv.mul ih
theorem continuous_raw:Continuous (raw T):=by
 apply continuous_pi;intro q
 have c (i:Chord T):Continuous (fun A:E→SU2=>chords T A i):=walk_cont (T.loopAt i.val)
 cases q with
 | one i=>exact (continuous_subtypeVal.comp (c i)).matrix_trace
 | two i j=>exact (continuous_subtypeVal.comp ((c i).mul (c j))).matrix_trace
 | three i j k=>exact (continuous_subtypeVal.comp (((c i).mul (c j)).mul (c k))).matrix_trace
abbrev Image:=Set.range (raw T)
def readMap:C(E→SU2,Image T):=⟨fun A=>⟨raw T A,⟨A,rfl⟩⟩,(continuous_raw T).subtype_mk _⟩
theorem onto:Function.Surjective (readMap T):=by rintro ⟨y,A,rfl⟩;exact ⟨A,rfl⟩
instance imageCompact:CompactSpace (Image T):=isCompact_iff_compactSpace.mp (isCompact_range (continuous_raw T))
theorem true_quotient:IsQuotientMap (readMap T):=IsQuotientMap.of_surjective_continuous (onto T) (readMap T).continuous
theorem same_read (A B:E→SU2):(readMap T) A=(readMap T) B ↔ ∃g:V→SU2,B=Γ.gauge g A:=by
 rw [actual_graph T]
 constructor
 · intro h;have hh:=congrArg Subtype.val h
   exact ⟨fun i=>congrFun hh (.one i),fun i j=>congrFun hh (.two i j),fun i j k=>congrFun hh (.three i j k)⟩
 · intro h;apply Subtype.ext;funext q;cases q with
   | one i=>exact h.single i
   | two i j=>exact h.double i j
   | three i j k=>exact h.triple i j k
def coord (q:Reading (Chord T)):C(Image T,ℂ):=⟨fun x=>x.val q,(continuous_apply q).comp continuous_subtypeVal⟩
def algebra:StarSubalgebra ℂ C(Image T,ℂ):=StarAlgebra.adjoin ℂ (Set.range (coord T))
theorem dense_polys:Dense (algebra T:Set C(Image T,ℂ)):=by
 have sep:(algebra T).SeparatesPoints:=by
   intro x y ne
   have ex:∃i,x.val i≠y.val i:=by by_contra! h;exact ne (Subtype.ext (funext h))
   obtain ⟨i,v⟩:=ex;exact ⟨_,⟨coord T i,StarAlgebra.subset_adjoin ℂ _ ⟨i,rfl⟩,rfl⟩,v⟩
 rw [dense_iff_closure_eq,←StarSubalgebra.topologicalClosure_coe,ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep];rfl
variable [Fintype V] [Fintype E]
theorem descends (f:C(E→SU2,ℂ))(inv:Γ.GaugeInvariant f):
 ∃g:C(Image T,ℂ),g.comp (readMap T)=f:=by
 let rep:=Function.surjInv (onto T)
 have sec:=Function.rightInverse_surjInv (onto T)
 let g:=fun y:Image T=>f (rep y)
 have go: g ∘ readMap T=f:=by
   funext x;obtain ⟨k,eq⟩:=(same_read T x (rep (readMap T x))).1 (sec _).symm
   change f (rep (readMap T x))=f x;rw [eq];exact inv _ _
 exact ⟨⟨g,(true_quotient T).continuous_iff.mpr (go ▸ f.continuous)⟩,ContinuousMap.ext (congrFun go)⟩
def asState (f:C(Image T,ℂ)):Γ.gaussSpace:=
 let F:=f.comp (readMap T)
 have hi:Γ.GaugeInvariant F:=fun A g=>congrArg f ((same_read T A (Γ.gauge g A)).2 ⟨g,rfl⟩).symm
 ⟨embed F,by rw [←Γ.gaussMean_fix hi];exact Γ.embed_gauss_mem F⟩
theorem continuous_asState:Continuous (asState T):=by
 apply Continuous.subtype_mk
 exact embed.continuous.comp (ContinuousMap.continuous_precomp _)
theorem gauss_wilson_total:DenseRange (fun f:algebra T=>asState T f):=by
 let Y:=Set.range (fun f:algebra T=>asState T f)
 have cover:∀p:cylindricalPolynomial E,Γ.polynomialState p∈closure Y:=by
   intro p;obtain ⟨f,eq⟩:=descends T (Γ.gaussMean p) (Γ.gaussMean_invariant p)
   have img:asState T f∈closure Y:=(continuous_asState T).map_mem_closure (dense_polys T f) (fun g hg=>⟨⟨g,hg⟩,rfl⟩)
   have same:asState T f=Γ.polynomialState p:=by apply Subtype.ext;exact congrArg embed eq
   rwa [same] at img
 intro ψ
 apply isClosed_closure.closure_subset_iff.mpr (fun x hx=>by obtain ⟨p,rfl⟩:=hx;exact cover p)
 exact Γ.gauge_polynomial_L2_total ψ
#print axioms same_read
#print axioms gauss_wilson_total
end LQG.Kinematics.Graph.WilsonQuotientDensity

