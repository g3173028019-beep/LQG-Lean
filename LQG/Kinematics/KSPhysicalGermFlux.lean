import LQG.Kinematics.KSScalarTripleFluxDefect
import LQG.Kinematics.AnalyticMeshManifoldTotalWeyl
/-! Map the coordinate tensor theorem to a genuine cooriented surface
on the common adapted graph. A germ in the plane, or an endpoint
outside the disk, contributes zero; the second endpoint acts on the
right with the inverse. Repetitions use identical physical signs. -/
noncomputable section
namespace LQG.Kinematics.KS
open Lean.Grind
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.AtlasGeom
open LQG.Kinematics.PetalOrientation (Spin)
attribute [local instance] Classical.propDecidable
variable {P R K:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
variable {S:Space P}{es:List (Edge S R)}{D:Graph es}{a:Cell D}{τ:R}
def actualSide (d:Disk a τ){f:R→P}{marks:List P}(b:Atom f marks)(start:Bool):Side:=
 if d.region (f (endTime b start)) ∧ d.level (f (endTime b start))=0 then germSide b start d.level else .on
theorem factorSide (d:Disk a τ){f:R→P}{marks:List P}(b:Atom f marks)(start:Bool)(u:Spin R):
 d.factor (fun _=>u) b start=atGerm (actualSide d b start) u:=by
 by_cases h:d.region (f (endTime b start)) ∧ d.level (f (endTime b start))=0 <;> simp [actualSide,Disk.factor,h,atGerm]
def ports (d:Disk a τ){fs:List (Edge S R)}{F:Graph fs}(s:Cell F):Ports:=
 (actualSide d s.atom true,actualSide d s.atom false)
theorem rot_actual (d:Disk a τ){fs:List (Edge S R)}{F:Graph fs}(s:Cell F)(u:Spin R)
 (A:Atom s.edge.path F.marks→Spin R):d.rot (fun _=>u) A s.atom=
 (atGerm (ports d s).1 u)*A s.atom*(atGerm (ports d s).2 u)⁻¹:=by
 rw [Disk.rot,factorSide,factorSide];rfl
variable [CommRing K]
theorem measured_defect (d:Disk a τ){fs:List (Edge S R)}{F:Graph fs}
 (reads:List (Cell F))(c:K)(u:16*(c*c)= -1)(value:Axis→K)(axis:Axis)(f:Index reads→K)(z:Index reads):
 extract (herm (ports d) reads c value) axis f z=value axis*f z:=scalar (ports d) reads c u value axis f z 
#print axioms factorSide
#print axioms measured_defect
end LQG.Kinematics.KS
