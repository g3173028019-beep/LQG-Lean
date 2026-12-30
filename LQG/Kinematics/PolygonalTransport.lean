import LQG.Kinematics.CubicRefinement
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
/-! A single random SU(2) connection on **every** spatial straight segment
in R³, hence every polygonal path, with no chosen lattice. Independent Haar
frames are indexed by line/point incidences. Ratios on one supporting line
compose exactly even through retracings; different supporting lines retain
independent degrees of freedom at a common geometric vertex. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open MeasureTheory MeasureTheory.Measure AffineSubspace
open LQG.Kinematics.Graph.Infinite (edgeLaw)
abbrev Point := Fin 3 → ℝ
abbrev Line := AffineSubspace ℝ Point
abbrev Segment := Point × Point
abbrev Flag := Line × Point
abbrev Frames := Flag → SU2
def carrier (x y : Point) : Line := affineSpan ℝ ({x,y}:Set Point)
def ends (s : Segment) (b : Bool) : Flag := (carrier s.1 s.2,if b then s.2 else s.1)
def field (a : Frames) (s : Segment) : SU2 := (a (ends s false))⁻¹ * a (ends s true)

theorem measurable_field : Measurable field := measurable_pi_iff.mpr fun s =>
  (measurable_pi_apply (ends s false)).inv.mul (measurable_pi_apply (ends s true))

theorem unit (a : Frames) (x : Point) : field a (x,x)=1 := by simp [field,ends]
theorem flip (a : Frames) (x y : Point) : field a (y,x)=(field a (x,y))⁻¹ := by
  have h : carrier y x=carrier x y := affineSpan_pair_comm
  simp [field,ends,h]
theorem join (a : Frames) (x z y : Point) (hz : z ∈ carrier x y) :
    field a (x,z)*field a (z,y)=field a (x,y) := by
  by_cases hx : z=x
  · subst z; simp [unit]
  by_cases hy : z=y
  · subst z; simp [unit]
  have h₁ : carrier x z=carrier x y := affineSpan_pair_eq_of_right_mem_of_ne hz hx
  have h₂ : carrier z y=carrier x y := affineSpan_pair_eq_of_left_mem_of_ne hz hy
  simp [field,ends,h₁,h₂,mul_assoc]

def segments : Graph Point Segment := ⟨Prod.fst,Prod.snd⟩
def hol {x y : Point} (p : segments.Walk x y) (a : Frames) := p.eval (field a)
theorem concatenate {x y z} (p : segments.Walk x y) (q : segments.Walk y z) (a : Frames) :
    hol (p.append q) a = hol p a * hol q a := p.eval_append _ _
theorem reversed {x y} (p : segments.Walk x y) (a : Frames) : hol p.rev a = (hol p a)⁻¹ := p.eval_rev _

def shift (g : Point→SU2) (a : Frames) (i : Flag) := a i * (g i.2)⁻¹
theorem shift_haar (g : Point→SU2) : MeasurePreserving (shift g) (edgeLaw Flag) (edgeLaw Flag) := by
  have h (i : Flag) : MeasurePreserving (fun u : SU2=> u*(g i.2)⁻¹) H H := measurePreserving_mul_right H _
  refine ⟨measurable_pi_iff.mpr (fun i => (h i).measurable.comp (measurable_pi_apply i)),?_⟩
  change (edgeLaw Flag).map (fun a i => a i*(g i.2)⁻¹) = _
  rw [infinitePi_map_pi (fun _:Flag=>H) (fun i=>(h i).measurable)]; simp_rw [(h _).map_eq]

theorem gauge_field (g : Point→SU2) (a : Frames) : field (shift g a) = segments.gauge g (field a) := by
  funext e; simp [field,ends,segments,Graph.gauge,shift,mul_assoc]
theorem gauge_paths (g : Point→SU2) {x y} (p : segments.Walk x y) (a : Frames) :
    hol p (shift g a) = g x * hol p a * (g y)⁻¹ := by simp [hol,gauge_field,Walk.eval_gauge]

def flagMap (f : Point ≃ᵃ[ℝ] Point) (i : Flag) : Flag := (i.1.map f.toAffineMap,f i.2)
theorem flag_inj (f : Point ≃ᵃ[ℝ] Point) : Function.Injective (flagMap f) := by
  rintro ⟨L,x⟩ ⟨M,y⟩ eq
  have hf : L.map f.toAffineMap=M.map f.toAffineMap := congrArg Prod.fst eq
  have hs : x=y := f.injective (congrArg Prod.snd eq)
  apply Prod.ext _ hs
  ext z; have hz := Set.ext_iff.mp (congrArg SetLike.coe hf) (f z)
  simpa [AffineSubspace.coe_map] using hz

def pullFrames (f : Point ≃ᵃ[ℝ] Point) (a : Frames) := a ∘ flagMap f
theorem affine_haar (f : Point ≃ᵃ[ℝ] Point) : MeasurePreserving (pullFrames f) (edgeLaw Flag) (edgeLaw Flag) :=
  Cubic.reindex ⟨_,flag_inj f⟩
theorem affine_field (f : Point ≃ᵃ[ℝ] Point) (a : Frames) (x y : Point) :
    field (pullFrames f a) (x,y) = field a (f x,f y) := by
  have h : (carrier x y).map f.toAffineMap = carrier (f x) (f y) := by
    simp [carrier,AffineSubspace.map_span]
  simp [field,ends,pullFrames,flagMap,h]

def law : Measure (Segment→SU2) := (edgeLaw Flag).map field
instance law_probability : IsProbabilityMeasure law := (Measure.isProbabilityMeasure_map_iff measurable_field.aemeasurable).mpr inferInstance

theorem gauge_invariance (g : Point→SU2) : MeasurePreserving (segments.gauge g) law law := by
  have hm : Measurable (segments.gauge g) := measurable_pi_iff.mpr (fun e =>
    (measurable_const.mul (measurable_pi_apply e)).mul measurable_const)
  refine ⟨hm,?_⟩; rw [law,Measure.map_map hm measurable_field]
  have eq : segments.gauge g ∘ field = field ∘ shift g := funext (fun a => (gauge_field g a).symm)
  rw [eq,← Measure.map_map measurable_field (shift_haar g).measurable,(shift_haar g).map_eq]

theorem affine_invariance (f : Point ≃ᵃ[ℝ] Point) :
    MeasurePreserving (fun a : Segment→SU2 => fun s : Segment => a (f s.1,f s.2)) law law := by
  let t (a : Segment→SU2) (s : Segment) := a (f s.1,f s.2)
  have hm : Measurable t := measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  refine ⟨hm,?_⟩; change law.map t=law; rw [law,Measure.map_map hm measurable_field]
  have eq : t ∘ field=field ∘ pullFrames f := by funext a s; exact (affine_field f a s.1 s.2).symm
  rw [eq,← Measure.map_map measurable_field (affine_haar f).measurable,(affine_haar f).map_eq]

#print axioms join
#print axioms gauge_paths
#print axioms gauge_invariance
#print axioms affine_invariance
end LQG.Kinematics.Graph.PL
