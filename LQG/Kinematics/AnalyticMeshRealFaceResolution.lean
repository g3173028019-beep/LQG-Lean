import LQG.Kinematics.AnalyticMeshRealFaceShellHaar
/-! Pinned physical end-to-end result. The boundary of a face is a typed
closed walk of the actual embedded analytic subarcs of one continuum
query graph. This is not an abstract Wilson word with unspecified link
measure. Any finite requested subset of faces can be shelled. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.FaceLaw
open MeasureTheory Set
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open FaceElimination (Cut ShellOK Valid Surface steps)
open SpatialPW (Links hols physical physical_product)
variable {M F:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
def meshGraph (J:Finset (Arc M)):PetalOrientation.Graph M (Links J):=⟨fun e=>(physical J e).path 0,fun e=>(physical J e).path 1⟩
structure CellSheet (J:Finset (Arc M))(F:Type) where
 base:F→M
 face:∀f,(meshGraph J).Walk (base f) (base f)
 dual:PetalOrientation.Graph (Option F) (Links J)
 occurrence:∀f e,e∈(steps (face f)).map Prod.fst ↔ dual.s e=some f ∨ dual.t e=some f
 simple:∀f,((steps (face f)).map Prod.fst).Nodup
 connected:∀f,Nonempty (dual.Walk none (some f))
def CellSheet.native {J:Finset (Arc M)}(G:CellSheet J F):Surface M (Links J) F:=
 ⟨meshGraph J,G.base,G.face,G.dual,G.occurrence,G.simple,G.connected⟩
def CellSheet.read {J:Finset (Arc M)}(G:CellSheet J F)(f:F)(A:Arc M→SU2):SU2:=travel (hols J A) (steps (G.face f))
/-- A literal i.i.d. product chart whose pivot slots read **these**
physical neighboring face holonomies and whose other slots read the old
individual links. This is equivalent to joint independence even after
keeping all remaining slots. No conditioning on the entire boundary
or unrestricted bulk constraints is asserted. -/
theorem CellSheet.joint {J:Finset (Arc M)}(G:CellSheet J F)(xs:List F)(nd:xs.Nodup):
 ∃p:List (Cut (Links J) F),Valid G.native.sheet xs p ∧
 (∀A c, c∈p→(whole p (hols J A)) c.pivot=G.read c.face A) ∧
 (∀A e,(∀c∈p,e≠c.pivot)→(whole p (hols J A)) e=A (physical J e)) ∧
 (∀s:Links J→Set SU2,(∀i,MeasurableSet (s i))→law ((whole p∘hols J)⁻¹' (Set.pi Set.univ s))=∏i,H (s i)):=by
 obtain ⟨p,v⟩:=G.native.sheet.plan xs nd
 refine ⟨p,v,?_,fun A e h=>untouched p (hols J A) e h,manifold_rectangles J p v.shell⟩
 intro A c h;rw [original p v.shell (hols J A) c h,v.exactFaces c h];rfl
#print axioms CellSheet.joint
end LQG.Kinematics.Graph.ManifoldAL.FaceLaw
