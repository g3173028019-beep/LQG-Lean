import LQG.Geometry.SpinParity
import LQG.Geometry.FiniteLegGauss
import LQG.Geometry.FluxTetrahedron

namespace LQG.Geometry.ActualAL
noncomputable section
open Matrix Finset
open LQG.Geometry.PauliGrasp LQG.Geometry.ALFinite LQG.Geometry.ALGauss
open LQG.Geometry.SpinParity LQG.Geometry.FiniteLegLift LQG.Geometry.FiniteLegGauss
open LQG.Geometry.FluxTetrahedron
open LQG.Kinematics.Graph.SpinDiff (J J_cycle)

theorem local_lie (n : ℕ) (a b : Axis) :
    br (localSpin n a) (localSpin n b)=rot a b (localSpin n) := by
  have hxy := J_cycle n .x .y .z (Or.inl ⟨rfl,rfl,rfl⟩)
  have hyz := J_cycle n .y .z .x (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
  have hzx := J_cycle n .z .x .y (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
  cases a <;> cases b <;> simp only [localSpin,index,br,rot]
  · exact sub_self _
  · exact hxy
  · rw [← hzx]; abel
  · rw [← hxy]; abel
  · exact sub_self _
  · exact hyz
  · exact hzx
  · rw [← hyz]; abel
  · exact sub_self _

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev dim (n : ι→ℕ) (i : ι) := Fin (n i+1)
abbrev SpinBasis (n : ι→ℕ) := ∀ i, dim n i
def geomLegs (n : ι→ℕ) : Legs ι (SpinBasis n) := lifted (dim n) (fun i=>localSpin (n i))

theorem legs_herm (n : ι→ℕ) (i : ι) (a : Axis) :
    (geomLegs n i a)ᴴ=geomLegs n i a :=
  lift_hermitian (dim n) _ (fun k b=>local_herm (n k) b) i a

theorem legs_commute (n : ι→ℕ) (i j : ι) (hij : i≠j) (a b : Axis) :
    geomLegs n i a * geomLegs n j b=geomLegs n j b*geomLegs n i a :=
  commuting (dim n) i j hij _ _

theorem geom_x (n : ι→ℕ) (i : ι) :
    cjM (geomLegs n i .x)=geomLegs n i .x := by
  have h : (localSpin (n i) .x).map (starRingEnd ℂ)=((1:ℝ):ℂ) • localSpin (n i) .x := by
    simpa using local_x (n i)
  simpa [geomLegs,lifted] using conjugate_lift (dim n) i _ 1 h
theorem geom_y (n : ι→ℕ) (i : ι) :
    cjM (geomLegs n i .y)=-geomLegs n i .y := by
  have h : (localSpin (n i) .y).map (starRingEnd ℂ)=((-1:ℝ):ℂ) • localSpin (n i) .y := by
    simpa using local_y (n i)
  simpa [geomLegs,lifted] using conjugate_lift (dim n) i _ (-1) h
theorem geom_z (n : ι→ℕ) (i : ι) :
    cjM (geomLegs n i .z)=geomLegs n i .z := by
  have h : (localSpin (n i) .z).map (starRingEnd ℂ)=((1:ℝ):ℂ) • localSpin (n i) .z := by
    simpa using local_z (n i)
  simpa [geomLegs,lifted] using conjugate_lift (dim n) i _ 1 h

variable [LinearOrder ι]
def triples : Finset (Triple ι) := univ.filter (fun t => t.1<t.2.1 ∧ t.2.1<t.2.2)
def orientation (tangents : ι→V) (t : Triple ι) : ℝ :=
  let a := jac (tangents t.1) (tangents t.2.1) (tangents t.2.2)
  if 0<a then 1 else if a<0 then -1 else 0

theorem triples_distinct (t : Triple ι) (ht : t∈(triples (ι:=ι))) : distinct t := by
  obtain ⟨h1,h2⟩ : t.1<t.2.1 ∧ t.2.1<t.2.2 := (mem_filter.mp ht).2
  exact ⟨ne_of_lt h1,ne_of_lt (lt_trans h1 h2),ne_of_lt h2⟩

/-- Full finite-valence AL signed radicand, stripped of universal scale,
    using actual group-derived local spin operators. -/
def actualQ (n : ι→ℕ) (tangents : ι→V) := raw (geomLegs n) triples (orientation tangents)

theorem actual_herm (n : ι→ℕ) (tangents : ι→V) : (actualQ n tangents)ᴴ=actualQ n tangents :=
  raw_hermitian _ _ _ triples_distinct (legs_herm n) (legs_commute n)

theorem actual_imaginary (n : ι→ℕ) (tangents : ι→V) : cjM (actualQ n tangents)=-actualQ n tangents :=
  raw_is_imaginary _ _ _ (geom_x n) (geom_y n) (geom_z n)

theorem actual_preserves_gauss (n : ι→ℕ) (tangents : ι→V) (v : SpinBasis n→ℂ)
    (hv : gauss (geomLegs n) v) :
    gauss (geomLegs n) (actualQ n tangents*ᵥv) :=
  lifted_volume_closed (dim n) (fun i=>localSpin (n i)) (fun i=>local_lie (n i)) _ _ v hv

theorem actual_partners (n : ι→ℕ) (tangents : ι→V) (v : SpinBasis n→ℂ) (r : ℝ)
    (hv : gauss (geomLegs n) v) (hn : v≠0) (he : actualQ n tangents*ᵥv=(r:ℂ) • v) :
    actualQ n tangents*ᵥcjV v=((-r:ℝ):ℂ) • cjV v ∧ cjV v≠0 ∧
      gauss (geomLegs n) (cjV v) := by
  obtain ⟨h1,h2⟩ := orientation_partner _ (actual_imaginary n tangents) v r he hn
  exact ⟨h1,h2,partner_gauss _ (geom_x n) (geom_y n) (geom_z n) v hv⟩

#print axioms local_lie
#print axioms legs_herm
#print axioms legs_commute
#print axioms actual_herm
#print axioms actual_imaginary
#print axioms actual_preserves_gauss
#print axioms actual_partners
end
end LQG.Geometry.ActualAL
