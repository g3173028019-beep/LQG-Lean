import LQG.Geometry.GraphVertexFlags

namespace LQG.Geometry.GraphGeometry
noncomputable section
open Matrix Finset
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open LQG.Geometry.GraphVertexFlags LQG.Geometry.VertexGaugeGeometry
open LQG.Geometry.VertexAreaGeneral (Side)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
local instance : DecidableEq E := Classical.decEq E
variable (Γ:LQG.Kinematics.Graph V E) (n:E→ℕ)

abbrev LocalMat (v:V) := Matrix (LocalBasis Γ n v) (LocalBasis Γ n v) ℂ

def graphTensor (A:∀ v:V,LocalMat Γ n v) : Matrix (Indices n) (Indices n) ℂ :=
  fun p q => ∏ v,A v (restrict Γ n p v) (restrict Γ n q v)

theorem graphTensor_mul (A B:∀ v:V,LocalMat Γ n v) :
    graphTensor Γ n (fun v=>A v*B v)=graphTensor Γ n A*graphTensor Γ n B := by
  ext p q
  simp only [graphTensor,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  rw [←(splitBasis Γ n).sum_comp]
  apply sum_congr rfl
  intro r _
  rw [prod_mul_distrib]
  rfl

def localP (v:V) : LocalMat Γ n v := endProjector (labels Γ n v) (incoming Γ v)

theorem projector_exact : magneticProjector Γ n=graphTensor Γ n (localP Γ n) := by
  ext p q
  exact graph_projector_actual Γ n p q

theorem local_reduction (v:V) (A:LocalMat Γ n v)
    (hA:∀ x,EndFixed (labels Γ n v) (incoming Γ v) x → EndFixed (labels Γ n v) (incoming Γ v) (A*ᵥx)) :
    localP Γ n v*A*localP Γ n v=A*localP Γ n v := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simp only [←mulVec_mulVec,localP]
  exact projector_identity _ _ _ (hA _ (projector_range _ _ x))

theorem tensor_reduction (A:∀ v:V,LocalMat Γ n v)
    (hA:∀ v, localP Γ n v*A v*localP Γ n v=A v*localP Γ n v) :
    magneticProjector Γ n*graphTensor Γ n A*magneticProjector Γ n=
      graphTensor Γ n A*magneticProjector Γ n := by
  simp only [projector_exact,←graphTensor_mul,hA]

def slot (v:V) (A:LocalMat Γ n v) (w:V) : LocalMat Γ n w :=
  if h:w=v then h.symm ▸ A else 1

def graphInsert (v:V) (A:LocalMat Γ n v) := graphTensor Γ n (slot Γ n v A)

theorem insertion_reduction (v:V) (A:LocalMat Γ n v)
    (hA:∀ x,EndFixed (labels Γ n v) (incoming Γ v) x → EndFixed (labels Γ n v) (incoming Γ v) (A*ᵥx)) :
    magneticProjector Γ n*graphInsert Γ n v A*magneticProjector Γ n=
      graphInsert Γ n v A*magneticProjector Γ n := by
  apply tensor_reduction
  intro w
  by_cases h:w=v
  · subst w
    simpa [slot] using local_reduction Γ n v A hA
  · simp only [slot,dif_neg h,Matrix.mul_one,Matrix.one_mul,localP,projection_is_idempotent]

/-- A genuine local gauge-invariant geometric insertion maps the actual
 full finite-graph Haar fixed magnetic space into itself. -/
theorem insertion_preserves (v:V) (A:LocalMat Γ n v)
    (hA:∀ x,EndFixed (labels Γ n v) (incoming Γ v) x → EndFixed (labels Γ n v) (incoming Γ v) (A*ᵥx))
    (x:Indices n→ℂ) (hx:x∈magneticFixed Γ n) :
    graphInsert Γ n v A*ᵥx∈magneticFixed Γ n := by
  have hP : magneticProjector Γ n*ᵥx=x := by simpa only [Matrix.mulVecLin_apply] using (magnetic_isProj Γ n).map_id x hx
  have h := congrArg (fun M=>M*ᵥx) (insertion_reduction Γ n v A hA)
  simp only [←mulVec_mulVec,hP] at h
  apply (magnetic_isProj Γ n).mem_iff_map_id.mpr
  simpa only [Matrix.mulVecLin_apply] using h

def vertexAreaOp (κ:ℝ) (v:V) (sides:Flag Γ v→Side) :=
  graphInsert Γ n v (areaEnd κ (labels Γ n v) (incoming Γ v) sides)

theorem vertex_area_preserves (κ:ℝ) (v:V) (sides:Flag Γ v→Side) (x:Indices n→ℂ)
    (hx:x∈magneticFixed Γ n) : vertexAreaOp Γ n κ v sides*ᵥx∈magneticFixed Γ n :=
  insertion_preserves Γ n v _ (fun y hy=>areaEnd_invariant κ _ _ sides y hy) x hx

def vertexVolumeOp (κ:ℝ) (v:V) [LinearOrder (Flag Γ v)] (tangents:Flag Γ v→LQG.Geometry.FluxTetrahedron.V) :=
  graphInsert Γ n v (volumeEnd κ (labels Γ n v) (incoming Γ v) tangents)

theorem change_instances {ι:Type} {f g:Fintype ι} {d e:DecidableEq ι} {n:ι→ℕ} {b:ι→Bool} {w:LQG.Geometry.ActualAL.SpinBasis n→ℂ}
    (h:@EndFixed ι f d n b w): @EndFixed ι g e n b w := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  exact h

def preservesWith {ι:Type} (f:Fintype ι) (d:DecidableEq ι) (n:ι→ℕ) (b:ι→Bool) (A:Matrix (LQG.Geometry.ActualAL.SpinBasis n) (LQG.Geometry.ActualAL.SpinBasis n) ℂ) : Prop :=
  letI : Fintype ι := f
  letI : DecidableEq ι := d
  ∀ w:LQG.Geometry.ActualAL.SpinBasis n→ℂ, EndFixed n b w → EndFixed n b (A*ᵥw)
theorem transfer_preserving {ι:Type} (f g:Fintype ι) (d e:DecidableEq ι) (n:ι→ℕ) (b:ι→Bool) (A:Matrix (LQG.Geometry.ActualAL.SpinBasis n) (LQG.Geometry.ActualAL.SpinBasis n) ℂ)
    (h:preservesWith f d n b A) : preservesWith g e n b A := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  exact h

set_option maxHeartbeats 500000 in
theorem vertex_volume_preserves (κ:ℝ) (v:V) [LinearOrder (Flag Γ v)] (tangents:Flag Γ v→LQG.Geometry.FluxTetrahedron.V)
    (x:Indices n→ℂ) (hx:x∈magneticFixed Γ n) : vertexVolumeOp Γ n κ v tangents*ᵥx∈magneticFixed Γ n :=
  by
    change graphInsert Γ n v (volumeEnd κ (labels Γ n v) (incoming Γ v) tangents)*ᵥx ∈ magneticFixed Γ n
    let A : LocalMat Γ n v := volumeEnd κ (labels Γ n v) (incoming Γ v) tangents
    let f : Fintype (Flag Γ v) := inferInstance
    let d : DecidableEq (Flag Γ v) := fun a b=>LinearOrder.toDecidableEq a b
    let e : DecidableEq (Flag Γ v) := fun a b=>Subtype.instDecidableEq a b
    have h1 : preservesWith f d (labels Γ n v) (incoming Γ v) A := by
      dsimp only [preservesWith,f,d,A]
      exact volumeEnd_invariant κ (labels Γ n v) (incoming Γ v) tangents
    have h0 := transfer_preserving f f d e (labels Γ n v) (incoming Γ v) A h1
    exact insertion_preserves Γ n v A h0 x hx

#print axioms graphTensor_mul
#print axioms projector_exact
#print axioms insertion_reduction
#print axioms insertion_preserves
#print axioms vertex_area_preserves
#print axioms vertex_volume_preserves
end
end LQG.Geometry.GraphGeometry
