import LQG.Kinematics.CurvedTransport
/-! The original complete PL field and every selected mesh of the new
curves have *joint independent* laws. On each smooth analytic carrier,
ordered real cut points induce independent successive Haar holonomies,
compatible with arbitrary further subdivisions, not independent copies
assigned to overlapping arcs. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory MeasureTheory.Measure PL
open LQG.Kinematics.Graph.Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
structure Mesh (K:Type*) where
  c:K ↪ AnalyticCurve
  len:K→ℕ
  t (k:K):Fin (len k+1) ↪o ℝ
namespace Mesh
variable {K:Type*} (T:Mesh K)
abbrev Atom:=(k:K) × Fin (T.len k)
def flagIndex : (k:K) × Fin (T.len k+1) ↪ Flags:=⟨fun s=>(T.c s.1,T.t s.1 s.2),by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  obtain rfl:=T.c.injective (congrArg Prod.fst h)
  have eq:i=j:=(T.t k).injective (congrArg Prod.snd h)
  subst j;rfl⟩
def cell (i:T.Atom):Edge:=arc (T.c i.1) (T.t i.1 i.2.castSucc) (T.t i.1 i.2.succ)
def read (a:Edge→SU2) (i:T.Atom):SU2:=a (T.cell i)
def slice (v:Flags→SU2) (i:T.Atom):SU2:=Interval.transport (fun t=>v (T.c i.1,t)) (T.t i.1 i.2.castSucc) (T.t i.1 i.2.succ)
theorem curve_grid:MeasurePreserving T.slice (edgeLaw Flags) (edgeLaw T.Atom):=by
  let idx:=T.flagIndex
  let eq:=MeasurableEquiv.piCurry (fun k (_:Fin (T.len k+1))=>SU2)
  have rearr:MeasurePreserving eq (edgeLaw ((k:K) × Fin (T.len k+1))) (infinitePi (fun k:K=>edgeLaw (Fin (T.len k+1)))):=
    ⟨eq.measurable,infinitePi_map_piCurry (fun k (_:Fin (T.len k+1))=>H)⟩
  let F (a:(k:K)→Fin (T.len k+1)→SU2) (k:K):=Interval.adjacent (T.len k) (a k)
  have step(k:K):MeasurePreserving (Interval.adjacent (T.len k)) (edgeLaw (Fin (T.len k+1))) (edgeLaw (Fin (T.len k))):=by
    simpa [edgeLaw,infinitePi_eq_pi,graphHaar] using Interval.adjacent_haar (T.len k)
  have block:MeasurePreserving F (infinitePi (fun k:K=>edgeLaw (Fin (T.len k+1)))) (infinitePi (fun k:K=>edgeLaw (Fin (T.len k)))):=by
    refine ⟨measurable_pi_iff.mpr (fun k=>(step k).measurable.comp (measurable_pi_apply k)),?_⟩
    have h:=infinitePi_map_pi (fun k:K=>edgeLaw (Fin (T.len k+1))) (fun k=>(step k).measurable)
    simp_rw [(step _).map_eq] at h;exact h
  let flat:=(MeasurableEquiv.piCurry (fun k (_:Fin (T.len k))=>SU2)).symm
  have last:MeasurePreserving flat (infinitePi fun k:K=>edgeLaw (Fin (T.len k))) (edgeLaw T.Atom) :=
    ⟨flat.measurable,infinitePi_map_piCurry_symm (fun k (_:Fin (T.len k))=>H)⟩
  exact last.comp (block.comp (rearr.comp (Cubic.reindex idx)))

theorem mixed_law:MeasurePreserving (fun a:Edge→SU2=>(straightPart a,T.read a)) Curved.law (PL.law.prod (edgeLaw T.Atom)):=by
  let C (a:Edge→SU2):=(straightPart a,T.read a)
  have cm:Measurable C:=straight_law.measurable.prodMk (measurable_pi_iff.mpr (fun i=>measurable_pi_apply (T.cell i)))
  refine ⟨cm,?_⟩;rw [Curved.law,Measure.map_map cm measurable_connection]
  have orig:MeasurePreserving PL.field (edgeLaw PL.Flag) PL.law:=⟨PL.measurable_field,rfl⟩
  exact (orig.prod T.curve_grid).map_eq

theorem mixed_embedded (J:Finset Segment) (clean:PL.Clean J) {D:Type*} [Fintype D] (i:D↪T.Atom):
    MeasurePreserving (fun a:Edge→SU2=>((fun j:J=>a (.inl j.val)),fun j:D=>a (T.cell (i j)))) Curved.law
      ((graphHaar J).prod (graphHaar D)) :=by
  have sel:MeasurePreserving (fun f:T.Atom→SU2=>fun j=>f (i j)) (edgeLaw T.Atom) (graphHaar D):=Interval.distinct_frames i
  exact ((PL.embedded_graph_haar J clean).prod sel).comp T.mixed_law
#print axioms curve_grid
#print axioms mixed_law
#print axioms mixed_embedded
end Mesh
end LQG.Kinematics.Graph.Curved
