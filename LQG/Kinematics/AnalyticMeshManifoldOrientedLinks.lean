import LQG.Kinematics.AnalyticMeshManifoldGraph
import LQG.Kinematics.AnalyticMeshSignedCoarseBlocks
/-! Real SU(2) link coordinates on a manifold with no Hilbert ordering,
linear ambient coordinate or orientability assumption. A chosen end of an
unordered endpoint pair is merely a bookkeeping device. Comparing a physical
path against that end converts independent unoriented coordinates into
true transport with inverse on path reversal. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R P Q:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
def endPair (x y:P):P→Prop:=fun u=>u=x∨u=y
def chooseIn (u:P→Prop)(hit:∃x,u x):P:=Classical.choose hit
def reference (x y:P):P:=chooseIn (endPair x y) ⟨x,Or.inl rfl⟩
theorem reference_actual (x y:P):reference x y=x ∨ reference x y=y:=Classical.choose_spec (show ∃p,endPair x y p from ⟨x,Or.inl rfl⟩)
theorem reference_unordered (x y:P):reference x y=reference y x:=by
 have h:endPair x y=endPair y x:=funext (fun u=>propext or_comm)
 unfold reference;congr 1
def along (x y:P):Bool:=decide (reference x y=x)
theorem along_flip {x y:P}(ne:x≠y):along y x= !along x y:=by
 have r:=reference_unordered y x
 rcases reference_actual x y with first|last
 · have rev:reference y x≠y:=by rw [r,first];exact ne
   simp only [along,decide_eq_true first,decide_eq_false rev,Bool.not_true]
 · have orig:reference x y≠x:=by rw [last];exact Ne.symm ne
   have rev:reference y x=y:=r.trans last
   simp only [along,decide_eq_true rev,decide_eq_false orig,Bool.not_false]
structure Oriented (P R:Type) [Field R] where
 read:(P→Prop)→P→P→Spin R
 opposite:∀k x y,x≠y→read k y x=(read k x y)⁻¹
def fromBank (A:(P→Prop)→Spin R):Oriented P R where
 read k x y:=signed (along x y) (A k)
 opposite k x y ne:=by rw [along_flip ne];cases along x y <;> simp [signed,inv_inv]
def Oriented.onAtom (W:Oriented P R){f:R→P}{m:List P}(e:Atom f m):Spin R:=W.read (imageKey e) (f e.lo) (f e.hi)
def Oriented.transport (W:Oriented P R){f:R→P}{m:List P}{l h:R}(T:Tree f m l h):Spin R:=foldWord W.onAtom (leaves T)
theorem Oriented.leaf (W:Oriented P R){f:R→P}{m:List P}(e:Atom f m):W.transport (.leaf e)=W.onAtom e:=by simp only [Oriented.transport,leaves,foldWord,unitR]
theorem Oriented.join (W:Oriented P R){f:R→P}{m:List P}{l s h:R}(T:Tree f m l s)(U:Tree f m s h):
 W.transport (.join T U)=W.transport T*W.transport U:=fold_join _ _ _
theorem Oriented.tree_independent (W:Oriented P R){f:R→P}{m:List P}{l h:R}(T U:Tree f m l h):
 W.transport T=W.transport U:=congrArg (foldWord W.onAtom) (unique_leaves T U)
theorem Oriented.reversed_atom (W:Oriented P R){f:R→P}{m:List P}(e:Atom f m)(inj:embedding f):W.onAtom (flipAtom e)=(W.onAtom e)⁻¹:=by
 have key:=same_key e (flipAtom e) (flip_equiv e)
 have lo:flip f (flipAtom e).lo=f e.hi:=by change f (1-(1-e.hi))=f e.hi;congr 1 <;> grind
 have hi:flip f (flipAtom e).hi=f e.lo:=by change f (1-(1-e.lo))=f e.lo;congr 1 <;> grind
 simp only [onAtom,←key,lo,hi,W.opposite _ _ _ (separated_ends e inj)]
#print axioms Oriented.reversed_atom
#print axioms Oriented.tree_independent
end LQG.Kinematics.AnalyticMesh.AtlasGeom
