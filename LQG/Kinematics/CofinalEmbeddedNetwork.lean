import LQG.Kinematics.AnalyticGraphCutMesh
import LQG.Kinematics.SpinGraphEmbeddedMarginal
import LQG.Kinematics.PinnedModeDetection
/-! Every finite query of the independent holonomy coordinates factors
pointwise through one actual embedded graph, whose genuine edges carry
independent Haar laws. This is a cofinality result, not an appeal to
density of a handpicked graph list. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh
open PL Set Filter MeasureTheory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq Classical.propDecidable
namespace Grid
variable (M:Grid)
def path (i:M.Atom):List Piece:=[M.piece i]
theorem singleton_split {p e:Piece} {a b:List Piece} (h:[p]=a++e::b):a=[] ∧ e=p ∧ b=[]:=by
  cases a with
  | nil=>simp only [List.nil_append,List.cons.injEq] at h;exact ⟨rfl,h.1.symm,h.2.symm⟩
  | cons k ks=>have l:=congrArg List.length h;simp at l
theorem embedded:Network.Embedded M.path:=by
  constructor
  · intro i;constructor
    · intro e he;have eq:e=M.piece i:=List.mem_singleton.mp he;rw [eq];exact (M.forward i).ne
    · intro a e b eq q _;obtain ⟨rfl,rfl,rfl⟩:=singleton_split eq;simp [trace_nil]
  · intro i a e b eq q inside j ne;obtain ⟨rfl,rfl,rfl⟩:=singleton_split eq
    rw [path,trace_one];exact fun hh=>ne (M.unique_interior i j inside hh).symm
theorem measure:MeasurePreserving (Network.read M.path) Pin.NZLaw (graphHaar M.Atom):=
  Network.independent_haar _ M.embedded (fun i=>by simp [path])
def atMark (c:M.tracks) {x:ℝ} (hx:x∈M.marksAt c):Fin (M.next c+1):=(M.order c).symm ⟨x,hx⟩
def between (c:M.tracks) {x y:ℝ} (hx:x∈M.marksAt c) (hy:y∈M.marksAt c) (g:M.Atom→SU2):SU2:=
  PL.word _ (M.atMark c hx) (M.atMark c hy) (fun i=>g ⟨c,i⟩)
theorem between_actual (c:M.tracks) {x y:ℝ} (hx:x∈M.marksAt c) (hy:y∈M.marksAt c) (z:Pin.Seed):
    M.between c hx hy (Network.read M.path z)=GermDiff.rel z c.val x y:=by
  let f:=fun i:Fin (M.next c+1)=>Pin.atParam z c.val (M.t c i)
  have eq:(fun j:Fin (M.next c)=>Network.read M.path z ⟨c,j⟩)=Interval.adjacent _ f:=by
    funext j;simp only [Network.read,path,word,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one];rfl
  rw [between,eq,PL.word_on_frames];change (Pin.atParam z c.val (M.t c (M.atMark c hx)))⁻¹*Pin.atParam z c.val (M.t c (M.atMark c hy))=_
  unfold atMark;rw [M.index hx,M.index hy];rfl
theorem prefix_cts (n:ℕ) (i:Fin (n+1)):Continuous (fun u:Fin n→SU2=>PL.accumulate n u i):=by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>
    refine Fin.cases continuous_const (fun j=>?_) i
    exact (continuous_apply 0).mul ((ih j).comp (continuous_pi (fun k=>continuous_apply k.succ)))
theorem between_cts (c:M.tracks) {x y:ℝ} (hx:x∈M.marksAt c) (hy:y∈M.marksAt c):Continuous (M.between c hx hy):=
  ((prefix_cts _ _).inv.mul (prefix_cts _ _)).comp (continuous_pi (fun j=>continuous_apply (⟨c,j⟩:M.Atom)))
end Grid
def radius (J:Finset Pin.Flag):ℝ:=∑p∈J,|p.2.val|
def forFlags (J:Finset Pin.Flag):Grid where
  tracks:=J.image Prod.fst
  times:=J.image (fun i=>i.2.val)
  R:=radius J
  nonneg:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
def owner (J:Finset Pin.Flag) (i:J):(forFlags J).tracks:=⟨i.val.1,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
theorem root_mark (J:Finset Pin.Flag) (i:J):(0:ℝ)∈(forFlags J).marksAt (owner J i):=Finset.mem_insert_self _ _
theorem pin_mark (J:Finset Pin.Flag) (i:J):i.val.2.val∈(forFlags J).marksAt (owner J i):=by
  apply Finset.mem_insert_of_mem;apply Finset.mem_union_left;apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩,abs_le.mp (Finset.single_le_sum (f:=fun p:Pin.Flag=>|p.2.val|) (fun p _=>abs_nonneg _) i.property)⟩
def rebuild (J:Finset Pin.Flag):C((forFlags J).Atom→SU2,J→SU2):=
  ⟨fun g i=>(forFlags J).between (owner J i) (root_mark J i) (pin_mark J i) g,
   continuous_pi (fun i=>(forFlags J).between_cts _ _ _)⟩
theorem cofinal (J:Finset Pin.Flag) (z:Pin.Seed):rebuild J (Network.read (forFlags J).path z)=Pin.restrict J z:=by
  funext i;change (forFlags J).between _ _ _ _=_
  rw [Grid.between_actual];simp only [GermDiff.rel,Pin.at_zero,Pin.at_ne,inv_one,one_mul];rfl
#print axioms Grid.measure
#print axioms Grid.between_actual
#print axioms cofinal
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Mesh
