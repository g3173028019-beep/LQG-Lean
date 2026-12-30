import LQG.SpinFoam.MixedSpinSummability
import Mathlib.Data.Finset.Powerset

/-! The labeled simplicial boundary of Δ⁵, a closed four-dimensional
triangulation. Its 6 four-simplices, 15 shared tetrahedra, 20 internal
triangles and 60 tetrahedron–triangle flags refer to actual subsets of the
six vertices, not independent dummy copies per Lorentzian vertex. A simplex
may use Lorentzian vertex amplitudes without asserting existence of a
globally nondegenerate Lorentzian classical triangulation of S⁴. -/
namespace LQG.SpinFoam.Magnetic.SphereFour
open LQG.Kinematics LQG.Kinematics.Graph Edge
open MeasureTheory Finset
noncomputable section

abbrev Node:=Fin 6
abbrev Triangle:Type:={s:Finset Node // s.card=3}
abbrev SharedTet:Type:={s:Finset Node // s.card=2}
abbrev Flag:=Σ t:Triangle,{s:Node // s∈t.val}

theorem triangle_count:Fintype.card Triangle=20:=by decide
theorem tetra_count:Fintype.card SharedTet=15:=by decide
theorem flag_count:Fintype.card Flag=60:=by decide

def triangle (v:Node)(e:Face):Triangle:=
  ⟨{v,v.succAbove e.1.1,v.succAbove e.1.2},by
    rw [card_insert_of_notMem,card_pair (Fin.succAbove_right_injective.ne e.2.ne)]
    simp [v.ne_succAbove]⟩

theorem triangle_valence (t:Triangle):degree triangle t=3:=by
  revert t;decide

def frontFlag (v:Node)(e:Face):Flag:=⟨triangle v e,⟨v.succAbove e.1.2,by simp [triangle]⟩⟩
def backFlag  (v:Node)(e:Face):Flag:=⟨triangle v e,⟨v.succAbove e.1.1,by simp [triangle]⟩⟩

def orientRay (v w:Node)(u:SU2):Spinor:=if v<w then ray u else reverseRay (ray u)
theorem orient_unit (v w:Node)(u:SU2):sizeSq (orientRay v w u)=1:=by
  unfold orientRay;split <;> first |exact ray_unit _|exact reverse_is_unit (ray_unit _)

theorem orient_cont (v w:Node):Continuous (orientRay v w):=by
  unfold orientRay;split_ifs
  · exact ray_cont
  · exact ((Complex.continuous_conj.comp ray_cont.snd).prodMk (Complex.continuous_conj.comp ray_cont.fst).neg)

def data (n:Triangle→ℕ)(A:Flag→SU2)(v:Node):Boundary where
  twoSpin := fun e=>n (triangle v e)
  source :=fun e=>orientRay v (v.succAbove e.1.1) (A (frontFlag v e))
  sink :=fun e=>orientRay v (v.succAbove e.1.2) (A (backFlag v e))
  source_norm :=fun _=>orient_unit _ _ _
  sink_norm :=fun _=>orient_unit _ _ _

abbrev flagHaar:Measure (Flag→SU2):=Measure.pi (fun _:Flag=>H)
instance flagProbability:IsProbabilityMeasure flagHaar:=inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _:Flag=>H)))

theorem vertex_cont (p γ:ℝ)(n:Triangle→ℕ)(v:Node)(c:ℕ):
   Continuous (fun A:Flag→SU2=>adjustedVertex p γ (data n A v) c):=by
  have C:=vertex_param_continuous (P:=Flag→SU2) (D:=fun A=>data n A v) (data n (fun _=>1) v) c
    (continuous_const (y:=γ)) (fun _ _=>rfl)
    (fun e=>(orient_cont _ _).comp (continuous_apply (frontFlag v e)))
    (fun e=>(orient_cont _ _).comp (continuous_apply (backFlag v e)))
  change Continuous (fun A:Flag→SU2=>finiteVertex γ (data n A v) c/((allDim (data n (fun _=>1) v))^p:ℝ))
  exact C.div_const _

theorem sphere_term_cont (p γ:ℝ)(n:Triangle→ℕ)(cross:Node→ℕ):
  Continuous (fun A:Flag→SU2=>foamTerm p (fun _=>γ) n (data n A) cross):=by
  let F(v:Node)(A:Flag→SU2):ℂ:=adjustedVertex p γ (data n A v) (cross v)
  have h(v:Node):Continuous (F v):=vertex_cont p γ n v (cross v)
  have H:Continuous (fun A=>∏v:Node,F v A):=continuous_finsetProd (univ:Finset Node) (fun v _=>h v)
  let C:ℂ:=((∏t:Triangle,dimSpin (n t):ℝ):ℂ)
  change Continuous (fun A=>C*(∏v:Node,F v A))
  exact H.const_mul C

theorem all_sphere_spins (p γ:ℝ)(cross:Node→ℕ)(hp:7/15 < p):
  (∀n,Integrable (fun A:Flag→SU2=>foamTerm p (fun _=>γ) n (data n A) cross) flagHaar) ∧
  Summable (fun n:Triangle→ℕ=>∫A,‖foamTerm p (fun _=>γ) n (data n A) cross‖ ∂flagHaar):=by
  apply absolute_spin_sum flagHaar p triangle (fun _ _ _=>γ) data cross (fun _ _ _ _=>rfl)
  · intro n
    exact (sphere_term_cont p γ n cross).aestronglyMeasurable
  · intro t;apply three_incident_threshold hp;rw [triangle_valence]

#print axioms triangle_valence
#print axioms all_sphere_spins
end
end LQG.SpinFoam.Magnetic.SphereFour
