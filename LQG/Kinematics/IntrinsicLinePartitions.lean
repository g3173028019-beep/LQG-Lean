import LQG.Kinematics.DiffeomorphismCovariantAL
/-! Arbitrarily many distinct physical analytic carriers can be marked
simultaneously. On each finite ordered window the successive actual
transports are iid Haar, jointly across different carriers; all overlapping
and reversed subarcs are noncommuting words in these common variables. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines
open PL Set MeasureTheory MeasureTheory.Measure
open Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
def atPoint (c:Carrier) (s t:ℝ):Arc:=⟨c,(chart c).path s,(chart c).path t,path_in c s,path_in c t⟩
structure Mesh (I:Type*) where
  lines:I↪Carrier
  n:I→ℕ
  time (i:I):Fin (n i+1)↪o ℝ
namespace Mesh
variable {I:Type*} (M:Mesh I)
abbrev Vert:=(i:I)×Fin (M.n i+1)
abbrev Edges:=(i:I)×Fin (M.n i)
def mark (i:M.Vert):Flag:=⟨M.lines i.1,(chart (M.lines i.1)).path (M.time i.1 i.2),path_in _ _⟩
theorem mark_inj:Function.Injective M.mark:=by
  rintro ⟨i,x⟩ ⟨j,y⟩ e;obtain rfl:=M.lines.injective (congrArg Flag.c e)
  have h:=congrArg ((chart (M.lines i)).clock ∘ Flag.x) e
  change (chart _).clock ((chart _).path (M.time i x))=(chart _).clock ((chart _).path (M.time i y)) at h
  simp only [Chart.read] at h;obtain rfl:=(M.time i).injective h;rfl
def edge (k:M.Edges):Arc:=atPoint (M.lines k.1) (M.time k.1 k.2.castSucc) (M.time k.1 k.2.succ)
def read (A:Connection) (k:M.Edges):SU2:=A (M.edge k)
theorem law_on_cells:MeasurePreserving M.read law (edgeLaw M.Edges):=by
  let eq:=MeasurableEquiv.piCurry (fun i (_:Fin (M.n i+1))=>SU2)
  have rear:MeasurePreserving eq (edgeLaw M.Vert) (infinitePi (fun i=>edgeLaw (Fin (M.n i+1)))):=
    ⟨eq.measurable,infinitePi_map_piCurry (fun i (_:Fin (M.n i+1))=>H)⟩
  let D (a:(i:I)→Fin (M.n i+1)→SU2) (i:I):=Interval.adjacent (M.n i) (a i)
  have step (i:I):MeasurePreserving (Interval.adjacent (M.n i)) (edgeLaw (Fin (M.n i+1))) (edgeLaw (Fin (M.n i))):=by
    simpa only [edgeLaw,infinitePi_eq_pi,graphHaar] using Interval.adjacent_haar (M.n i)
  have block:MeasurePreserving D (infinitePi (fun i:I=>edgeLaw (Fin (M.n i+1)))) (infinitePi (fun i:I=>edgeLaw (Fin (M.n i)))):=by
    refine ⟨measurable_pi_iff.mpr (fun i=>(step i).measurable.comp (measurable_pi_apply i)),?_⟩
    have p:=infinitePi_map_pi (fun i:I=>edgeLaw (Fin (M.n i+1))) (fun i=>(step i).measurable)
    simp_rw [(step _).map_eq] at p;exact p
  let flat:=(MeasurableEquiv.piCurry (fun i (_:Fin (M.n i))=>SU2)).symm
  have last:MeasurePreserving flat (infinitePi (fun i:I=>edgeLaw (Fin (M.n i)))) (edgeLaw M.Edges):=
    ⟨flat.measurable,infinitePi_map_piCurry_symm (fun i (_:Fin (M.n i))=>H)⟩
  have rm:Measurable M.read:=measurable_pi_iff.mpr (fun i=>measurable_pi_apply _)
  refine ⟨rm,?_⟩;change (framesLaw.map observe).map M.read=_;rw [Measure.map_map rm observe_meas]
  exact (last.comp (block.comp (rear.comp (Cubic.reindex ⟨_,M.mark_inj⟩)))).map_eq
theorem word_on_arcs (i:I) (s t:Fin (M.n i+1)) (w:Bank):
    PL.word _ s t (fun k=>M.read (observe w) ⟨i,k⟩)=observe w (atPoint (M.lines i) (M.time i s) (M.time i t)):=by
  let f (j:Fin (M.n i+1)):=w (M.mark ⟨i,j⟩)
  change PL.word _ s t (Interval.adjacent _ f)=_
  rw [PL.word_on_frames];rfl
#print axioms law_on_cells
#print axioms word_on_arcs
end Mesh
end LQG.Kinematics.Graph.AnalyticLines
