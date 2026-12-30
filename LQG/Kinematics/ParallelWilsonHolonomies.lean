import LQG.Kinematics.EmbeddedPolygonalGraph
import LQG.Kinematics.VertexMultiplicity
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Uncountably many explicit closed polygonal loops in disjoint horizontal
planes. Their complete joint holonomy law (not just pairwise marginals) is
independent normalized Haar, and each Wilson character is gauge invariant. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL.Wilson
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.Graph.Infinite (edgeLaw ordered)
open Matrix
set_option backward.isDefEq.respectTransparency false
def p₀ (z:ℝ) : Point := ![0,0,z]
def p₁ (z:ℝ) : Point := ![1,0,z]
def p₂ (z:ℝ) : Point := ![0,1,z]
def src (z:ℝ) (i:Fin 3) : Point := ![p₀ z,p₁ z,p₂ z] i
def tgt (z:ℝ) (i:Fin 3) : Point := ![p₁ z,p₂ z,p₀ z] i
def support (z:ℝ) (i:Fin 3) := carrier (src z i) (tgt z i)
def equation (i:Fin 3) (x:Point) : Prop := ![x 1=0,x 0+x 1=1,x 0=0] i

theorem on_support {z:ℝ} {i:Fin 3} {x:Point} (h:x∈support z i) : x 2=z ∧ equation i x := by
  obtain ⟨r,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  fin_cases i <;> norm_num [src,tgt,equation,p₀,p₁,p₂,AffineMap.lineMap_apply_module',Pi.smul_apply,Pi.sub_apply,Pi.add_apply]

theorem support_injective : Function.Injective (fun s : ℝ×Fin 3 => support s.1 s.2) := by
  rintro ⟨z,i⟩ ⟨w,j⟩ h
  change support z i = support w j at h
  have hs : src z i∈support w j := h ▸ left_mem_affineSpan_pair _ _ _
  have ht : tgt z i∈support w j := h ▸ right_mem_affineSpan_pair _ _ _
  obtain ⟨hz,H⟩ := on_support hs; have H' := (on_support ht).2
  have ze : z=w := by fin_cases i <;> simpa [src,p₀,p₁,p₂] using hz
  subst w; congr 1
  fin_cases i <;> fin_cases j <;> simp_all [src,tgt,equation,p₀,p₁,p₂]

theorem no_collapse (z:ℝ) (i:Fin 3) : src z i ≠ tgt z i := by
  intro h; have hx := congrFun h 0; have hy := congrFun h 1
  fin_cases i <;> norm_num [src,tgt,p₀,p₁,p₂] at *

def grid : LineGrid (ℝ×Fin 3) where
  len _ := 1
  support k := support k.1 k.2
  site k i := ![src k.1 k.2,tgt k.1 k.2] i
  injFlag := by
    rintro ⟨k,i⟩ ⟨l,j⟩ e
    have hk := support_injective (congrArg Prod.fst e); change k=l at hk; subst l
    have h := congrArg Prod.snd e
    have hij : i=j := by
      fin_cases i <;> fin_cases j <;> first | rfl | exact (no_collapse _ _ h).elim | exact (no_collapse _ _ h.symm).elim
    subst j; rfl
  lineEq k j := by fin_cases j; rfl

def face (z:ℝ) (a:Segment→SU2) := a (p₀ z,p₁ z)*a (p₁ z,p₂ z)*a (p₂ z,p₀ z)
theorem face_gauge (g:Point→SU2) (z:ℝ) (a:Segment→SU2) :
    face z (segments.gauge g a) = g (p₀ z)*face z a*(g (p₀ z))⁻¹ := by simp [face,segments,Graph.gauge,mul_assoc]
theorem character_gauge (g:Point→SU2) (z:ℝ) (a:Segment→SU2) (n:ℕ) :
    Spin.character n (face z (segments.gauge g a))=Spin.character n (face z a) := by rw [face_gauge,Spin.character_conjugate]

theorem continuum_faces : MeasurePreserving (fun a : Segment→SU2 => fun z:ℝ => face z a) law (edgeLaw ℝ) := by
  let idx : ℝ×Fin 3 ↪ grid.Atom := ⟨fun k => ⟨k,(0:Fin 1)⟩,fun _ _ h=>congrArg Sigma.fst h⟩
  have sides := (Cubic.reindex idx).comp grid.flat_haar
  let eqv := MeasurableEquiv.curry ℝ (Fin 3) SU2
  have rearr : MeasurePreserving eqv (edgeLaw (ℝ×Fin 3)) (infinitePi fun _:ℝ=>edgeLaw (Fin 3)) :=
    ⟨eqv.measurable,infinitePi_map_curry (fun (_:ℝ) (_:Fin 3)=>H)⟩
  have hp : MeasurePreserving (ordered 3) (edgeLaw (Fin 3)) H := by
    simpa [edgeLaw,infinitePi_eq_pi,graphHaar] using Infinite.ordered_Haar 2
  let F (a : ℝ→Fin 3→SU2) (z:ℝ) := ordered 3 (a z)
  have hf : MeasurePreserving F (infinitePi fun _:ℝ=>edgeLaw (Fin 3)) (edgeLaw ℝ) := by
    refine ⟨measurable_pi_iff.mpr (fun z=>hp.measurable.comp (measurable_pi_apply z)),?_⟩
    have H := infinitePi_map_pi (fun _:ℝ=>edgeLaw (Fin 3)) (fun _=>hp.measurable)
    simp_rw [hp.map_eq] at H; exact H
  have result := hf.comp (rearr.comp sides)
  convert result using 1
  funext a z; change _ = a (p₀ z,p₁ z)*(a (p₁ z,p₂ z)*(a (p₂ z,p₀ z)*1))
  simp [face,mul_assoc]

#print axioms continuum_faces
#print axioms character_gauge
end LQG.Kinematics.Graph.PL.Wilson
