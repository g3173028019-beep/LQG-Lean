import LQG.Geometry.OrientedVertex
import LQG.Geometry.ActualVolume
import LQG.Geometry.VertexAreaGeneral
import LQG.Kinematics.SpinHaarTwirl

namespace LQG.Geometry.VertexGaugeGeometry
noncomputable section
open Matrix Finset MeasureTheory
open scoped MatrixOrder ComplexOrder
open LQG.Geometry.ActualAL LQG.Geometry.ALFinite
open LQG.Geometry.OrientedVertex LQG.Geometry.ActualVolume
open LQG.Geometry.VertexAreaGeneral (Side area area_closed area_positive)
open LQG.Geometry.FluxTetrahedron (V)
open LQG.Kinematics.Graph (H)
open LQG.Kinematics.Graph.Spin (Dc)
variable {ι : Type} [Fintype ι]
section Basic
variable [DecidableEq ι]

def EndFixed (n : ι→ℕ) (incoming : ι→Bool) (v : SpinBasis n→ℂ) : Prop :=
  ∀ g,orientNet n incoming g*ᵥv=v

theorem transfer_invariant (n : ι→ℕ) (incoming : ι→Bool) (A : Mat (SpinBasis n))
    (hA : ∀ w,gauss (geomLegs n) w → gauss (geomLegs n) (A*ᵥw))
    (v : SpinBasis n→ℂ) (hv : EndFixed n incoming v) :
    EndFixed n incoming (orientOp n incoming A*ᵥv) := by
  apply (fixed_gauss n incoming _).mpr
  rw [op_into_outgoing]
  exact hA _ ((fixed_gauss n incoming v).mp hv)

theorem transfer_positive (n : ι→ℕ) (incoming : ι→Bool) (A : Mat (SpinBasis n))
    (hA:0≤A) : 0≤orientOp n incoming A :=
  (hA.posSemidef.conjTranspose_mul_mul_same (bridge n incoming)).nonneg

def areaEnd (κ:ℝ) (n : ι→ℕ) (incoming : ι→Bool) (sides : ι→Side) :=
  orientOp n incoming (area κ n sides)

theorem areaEnd_invariant (κ:ℝ) (n : ι→ℕ) (incoming : ι→Bool) (sides : ι→Side)
    (v : SpinBasis n→ℂ) (hv : EndFixed n incoming v) : EndFixed n incoming (areaEnd κ n incoming sides*ᵥv) :=
  transfer_invariant n incoming _ (fun w hw=>area_closed κ n sides w hw) v hv

theorem areaEnd_positive (κ:ℝ) (hk:0≤κ) (n : ι→ℕ) (incoming : ι→Bool) (sides : ι→Side) :
    0≤areaEnd κ n incoming sides := transfer_positive n incoming _ (area_positive κ hk n sides)

theorem oriented_continuous (n : ι→ℕ) (incoming : ι→Bool) (s t:SpinBasis n) :
    Continuous (fun g=>orientNet n incoming g s t) := by
  unfold orientNet tensor
  apply continuous_finsetProd
  intro i _
  cases hb:incoming i
  · simpa [atEnd,hb,LQG.Kinematics.Graph.Spin.D,Matrix.map_apply,Complex.star_def] using (Dc (n i)).matrix_elem (s i) (t i)
  · have hc : Continuous (fun g : Lightlike.SU2 => (Lightlike.SU2.spinMat (n i) g.val) (s i) (t i)) := (Dc (n i)).matrix_elem (s i) (t i)
    simpa [atEnd,hb,Matrix.map_apply,Function.comp_def] using (Complex.continuous_conj.comp hc)

/-- Actual normalized local Haar projector for arbitrary incident spin
 labels and orientation. -/
def endProjector (n : ι→ℕ) (incoming : ι→Bool) : Mat (SpinBasis n) :=
  fun s t=>∫ g,orientNet n incoming g s t ∂H

theorem projector_left (n : ι→ℕ) (incoming : ι→Bool) (h:Lightlike.SU2) :
    orientNet n incoming h * endProjector n incoming=endProjector n incoming := by
  ext s t
  change (∑ j,orientNet n incoming h s j*(∫ g,orientNet n incoming g j t ∂H))=_
  calc
    _ = ∫ g,(orientNet n incoming h*orientNet n incoming g) s t ∂H := by
      simp only [Matrix.mul_apply]
      rw [integral_finsetSum (f:=fun j g=>orientNet n incoming h s j*orientNet n incoming g j t)
          univ (fun j _=>(continuous_const.mul (oriented_continuous n incoming j t)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
      simp [integral_const_mul]
    _ = ∫ g,orientNet n incoming (h*g) s t ∂H := by simp_rw [orient_mul]
    _ = _ := integral_mul_left_eq_self (μ:=H) (fun g=>orientNet n incoming g s t) h

theorem projector_range (n : ι→ℕ) (incoming : ι→Bool) (v:SpinBasis n→ℂ) :
    EndFixed n incoming (endProjector n incoming*ᵥv) := by
  intro h
  rw [mulVec_mulVec,projector_left]

theorem projector_identity (n : ι→ℕ) (incoming : ι→Bool) (v:SpinBasis n→ℂ) (hv:EndFixed n incoming v) :
    endProjector n incoming*ᵥv=v := by
  funext s
  calc
    _ = ∫ g,(orientNet n incoming g*ᵥv) s ∂H := by
      change (∑ j,(∫ g,orientNet n incoming g s j ∂H)*v j)=_
      simp only [mulVec,dotProduct]
      rw [integral_finsetSum (f:=fun j g=>orientNet n incoming g s j*v j) univ
          (fun j _=>((oriented_continuous n incoming s j).mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))]
      simp [integral_mul_const]
    _ = v s := by simp_rw [show ∀ g,orientNet n incoming g*ᵥv=v from hv]; simp

theorem projection_is_idempotent (n : ι→ℕ) (incoming : ι→Bool) :
    endProjector n incoming * endProjector n incoming=endProjector n incoming := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [←mulVec_mulVec]
  exact projector_identity n incoming _ (projector_range n incoming v)

theorem projected_area (κ:ℝ) (n : ι→ℕ) (incoming : ι→Bool) (sides:ι→Side) (v:SpinBasis n→ℂ) :
    endProjector n incoming*ᵥ(areaEnd κ n incoming sides*ᵥ(endProjector n incoming*ᵥv))=
      areaEnd κ n incoming sides*ᵥ(endProjector n incoming*ᵥv) :=
  projector_identity n incoming _ (areaEnd_invariant κ n incoming sides _ (projector_range n incoming v))

end Basic
section Ordered
variable [LinearOrder ι]
def volumeEnd (κ:ℝ) (n : ι→ℕ) (incoming : ι→Bool) (tangents : ι→V) :=
  orientOp n incoming (Vop κ n tangents)

set_option maxHeartbeats 800000 in
theorem volumeEnd_invariant (κ:ℝ) (n : ι→ℕ) (incoming : ι→Bool) (tangents : ι→V)
    (v:SpinBasis n→ℂ) (hv:EndFixed n incoming v) : EndFixed n incoming (volumeEnd κ n incoming tangents*ᵥv) := by
  apply (fixed_gauss n incoming _).mpr
  change gauss (geomLegs n) (bridge n incoming *ᵥ (orientOp n incoming (Vop κ n tangents) *ᵥ v))
  rw [op_into_outgoing]
  exact V_closed κ n tangents _ ((fixed_gauss n incoming v).mp hv)

theorem volumeEnd_positive (κ:ℝ) (n : ι→ℕ) (incoming : ι→Bool) (tangents : ι→V) :
    0≤volumeEnd κ n incoming tangents := transfer_positive n incoming _ (V_positive κ n tangents)

theorem projected_volume (κ:ℝ) (n : ι→ℕ) (incoming : ι→Bool) (tangents:ι→V) (v:SpinBasis n→ℂ) :
    endProjector n incoming*ᵥ(volumeEnd κ n incoming tangents*ᵥ(endProjector n incoming*ᵥv))=
      volumeEnd κ n incoming tangents*ᵥ(endProjector n incoming*ᵥv) :=
  projector_identity n incoming _ (volumeEnd_invariant κ n incoming tangents _ (projector_range n incoming v))

end Ordered

#print axioms transfer_invariant
#print axioms transfer_positive
#print axioms volumeEnd_invariant
#print axioms areaEnd_invariant
#print axioms projector_identity
#print axioms projection_is_idempotent
#print axioms projected_volume
#print axioms projected_area
end
end LQG.Geometry.VertexGaugeGeometry
