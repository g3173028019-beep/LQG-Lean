import LQG.Kinematics.PolymerTetrahedralFluxMetric
/-! A tetrahedron embedded at four distinct marked points of any real
graph: the twelve finite flux-weighted dipoles and the base ket are
distinguished in the actual charge orbit, with its measured Gram. -/
namespace LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell
open Lean.Grind Matter Matter.Detours.Rig Window.Weyl
variable {K C X:Type} [CommRing K] [CommRing C] [DecidableEq X]
abbrev Dir:=Edge×Bool
def src (i:Dir):Vertex:=if i.2 then (ends i.1).2 else (ends i.1).1
def dst (i:Dir):Vertex:=if i.2 then (ends i.1).1 else (ends i.1).2
theorem distinct (i:Dir):src i≠dst i:=by
 obtain ⟨e,t⟩:=i;cases e <;> cases t <;> decide
theorem dir_inj (i j:Dir)(h:src i=src j)(k:dst i=dst j):i=j:=by
 obtain ⟨i,s⟩:=i;obtain ⟨j,t⟩:=j
 cases i <;> cases j <;> cases s <;> cases t <;> first | rfl | contradiction
def marks (p:Vertex→X):List X:=[p .a,p .b,p .c,p .d]
theorem member (p:Vertex→X)(v:Vertex):p v∈marks p:=by cases v <;> simp [marks]
variable (p:Vertex→X)(inj:∀i j,p i=p j→i=j)(m:Motion X→Prop)
def arc (i:Dir):Arrow (marks p):=⟨p (src i),p (dst i),member p _,member p _,fun h=>distinct i (inj _ _ h)⟩
theorem arc_inj (i j:Dir):arc p inj i=arc p inj j ↔ i=j:=by
 constructor
 · intro h;apply dir_inj
   · exact inj _ _ (congrArg Arrow.tail h)
   · exact inj _ _ (congrArg Arrow.head h)
 · intro h;rw [h]
def sample (z0:K)(o:Basis (marks p) m K)(i:Option Dir):Basis (marks p) m K:=
 carrier (marks p) m z0 o (i.map (arc p inj))
theorem tag_exact (t:K)(nz:t≠0)(sg:t≠ -t)(o:Basis (marks p) m K)(i j:Option Dir):
 sample p inj m t o i=sample p inj m t o j ↔ i=j:=by
 unfold sample;rw [index_exact (marks p) m t nz sg o]
 cases i <;> cases j <;> simp [arc_inj]
def oriented:List Dir:=all.map (fun e=>(e,false))++all.map (fun e=>(e,true))
def labels:List (Option Dir):=none::oriented.map some
theorem labels_exact:labels.Nodup:=by decide
def atIndex (d f:Ket C):Option Dir→Ket C
 | none=>d | some k=>mixed k.1 f
def packetCell (t:K)(o:Basis (marks p) m K)(d f:Ket C):List (Basis (marks p) m K × Ket C):=
 labels.map (fun i=>(sample p inj m t o i,atIndex d f i))
theorem diagonal [DecidableEq (Basis (marks p) m K)](s:Scalars C)(t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (marks p) m K)(d e f g:Ket C):
 amplitude (metric s) (packetCell p inj m t o d f) (packetCell p inj m t o e g)=
 fold labels (fun i=>magInner s (atIndex d f i) (atIndex e g i)):=by
 classical
 unfold amplitude packetCell;rw [mapped];apply congr_fold;intro i hi
 rw [mapped]
 rw [congr_fold labels _ (fun j=>if i=j then magInner s (atIndex d f i) (atIndex e g j) else 0)
  (by intro j _;simp only [tag_exact p inj m t nz sg o,metric])]
 rw [one_site labels labels_exact i _];simp [hi]
/-- Exact output norm for the complete four-face flux cell, with any
geometry-only subtraction incorporated into d, on every Gauss vector. -/
theorem response [DecidableEq (Basis (marks p) m K)](s:Scalars C)(t:K)(nz:t≠0)(sg:t≠ -t)
 (o:Basis (marks p) m K)(d f:Ket C)(hg:Gauss f):
 let q:=packetCell p inj m t o d f
 amplitude (metric s) q q=magInner s d d+60*magInner s f f:=by
 change amplitude _ _ _=_;rw [diagonal p inj m s t nz sg]
 dsimp only [labels,fold,atIndex];rw [mapped];unfold oriented;rw [fold_join,mapped,mapped]
 dsimp only [atIndex];have h:=total_flux_norm s f hg;grind
#print axioms tag_exact
#print axioms diagonal
#print axioms response
end LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell
