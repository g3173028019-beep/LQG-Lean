import LQG.Kinematics.IntertwinerTraceSeparation
import LQG.Kinematics.UniqueSmoothFluxMeasure
/-! The edge holonomies of any finite nonempty embedded arc network are
joint *independent* normalized Haar variables. Derived from private
conditional rotations and SU(2) Peter--Weyl separation of measures; no
assumption that each edge was one of the pinned generating edges. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
open PL Set Filter MeasureTheory MeasureTheory.Measure Spin Spin.PW
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
variable {E:Type*} [Fintype E]
def none:Fin 0→List Piece:=Fin.elim0
theorem edge_exposed (w:E→List Piece) (hw:Embedded w) (active:∀i,w i≠[]) (i:E):HasPrivate (w i) (remaining w i none):=by
  have non:¬trace (w i)⊆(∅:Set Point):=by
    cases eq:w i with
    | nil=>exact (active i eq).elim
    | cons e t=>exact fun h=>h ⟨e,List.mem_cons_self ..,e.s,left_mem_uIcc,rfl⟩
  obtain ⟨a,e,b,eq,q,inside,l,r,_⟩:=exposed (w i) (hw.1 i) isClosed_empty non
  refine ⟨a,e,b,eq,q,inside,l,r,?_⟩
  rintro (k|k)
  · by_cases e':k=i
    · simp [remaining,e',trace_nil]
    · simpa only [remaining,Sum.elim_inl,if_neg e'] using hw.2 i a e b eq q inside k e'
  · exact Fin.elim0 k
theorem mode_mean (w:E→List Piece) (hw:Embedded w) (active:∀i,w i≠[]) (s:E→Label):
    (∫z,graphCoefficient E s (read w z) ∂Pin.NZLaw)=(∫g, graphCoefficient E s g ∂graphHaar E):=by
  by_cases all:∀i,(s i).twiceJ=0
  · have one (g:E→SU2):graphCoefficient E s g=1:=by change (∏i,Spin.coefficient (s i) (g i))=1;simp [Surface.scalar_spin_zero _ (all _)]
    simp [one]
  · obtain ⟨i,ne⟩:=not_forall.mp all
    have z:=tensor_forgets_private w none i (edge_exposed w hw active i) s ne (1:C(Fin 0→SU2,ℂ))
    have ez:(∫z,graphCoefficient E s (read w z) ∂Pin.NZLaw)=0:=by
      change (∫z,tensorCoefficient s (read w z) ∂Pin.NZLaw)=0
      simpa only [ContinuousMap.one_apply,one_mul] using z
    rw [ez];symm;change (∫g,∏i,Spin.coefficient (s i) (g i) ∂graphHaar E)=0
    calc _=∏i,∫g,Spin.coefficient (s i) g ∂H:=integral_fintype_prod_eq_prod (fun i g=>Spin.coefficient (s i) g)
         _=0:=Finset.prod_eq_zero (Finset.mem_univ i) (Surface.nontrivial_mean _ ne)
theorem independent_haar (w:E→List Piece) (hw:Embedded w) (active:∀i,w i≠[]):MeasurePreserving (read w) Pin.NZLaw (graphHaar E):=by
  refine ⟨measured w,?_⟩
  let μ:=Pin.NZLaw.map (read w);let η:=graphHaar E
  letI:IsProbabilityMeasure μ:=(isProbabilityMeasure_map_iff (measured w).aemeasurable).mpr inferInstance
  let D:=Surface.expectation μ-Surface.expectation η
  have atoms:graphSpan E≤D.ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩
    change Surface.expectation μ _-Surface.expectation η _=0
    rw [Surface.expect_eq,Surface.expect_eq];apply sub_eq_zero.mpr
    change (∫g,graphCoefficient E s g ∂Pin.NZLaw.map (read w))=_
    rw [integral_map (measured w).aemeasurable (graphCoefficient E s).continuous.aestronglyMeasurable];exact mode_mean w hw active s
  have every (A:C(E→SU2,ℂ)):Surface.expectation μ A=Surface.expectation η A:=sub_eq_zero.mp (closure_minimal atoms D.isClosed_ker (graph_uniform_total _ A))
  change μ=η;apply ext_of_forall_integral_eq_of_IsFiniteMeasure;intro f
  let g:C(E→SU2,ℂ):=⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have eq:=every g;rw [Surface.expect_eq,Surface.expect_eq] at eq
  change (∫x,(f x:ℂ) ∂μ)=(∫x,(f x:ℂ) ∂η) at eq
  rw [integral_complex_ofReal,integral_complex_ofReal] at eq;exact_mod_cast eq
#print axioms mode_mean
#print axioms independent_haar
end LQG.Kinematics.Graph.Curved.Atlas.Cut.Network
