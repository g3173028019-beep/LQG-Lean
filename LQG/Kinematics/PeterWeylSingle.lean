import LQG.Kinematics.PeterWeylPackets
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Elementary one-edge Peter–Weyl completeness for matrix SU(2). The
algebraic span of all spin coefficients is exactly the polynomial algebra
in four fundamental matrix entries on determinant-one matrices. -/
noncomputable section
namespace LQG.Kinematics.Graph.Spin.PW
open scoped Matrix
def spinSpan : Submodule ℂ FunSpace := Submodule.span ℂ (Set.range coefficientC)
def monSpan : Submodule ℂ FunSpace := Submodule.span ℂ (Set.range mon)

theorem degree_le (n : ℕ) : degree n ≤ spinSpan := by
  rw [← exact_packet]; exact Submodule.span_mono (by rintro _ ⟨q,rfl⟩; exact ⟨_,rfl⟩)

theorem spinSpan_eq_monSpan : spinSpan = monSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨n,i,j⟩,rfl⟩
    have h : degree n ≤ monSpan := Submodule.span_mono (by rintro _ ⟨a,rfl⟩; exact ⟨a.val,rfl⟩)
    exact h (spin_mem n i j)
  · apply Submodule.span_le.mpr; rintro _ ⟨s,rfl⟩
    exact degree_le s.card (raw_mem s rfl)

theorem mon_mem (s : Multiset Coord) : mon s ∈ spinSpan :=
  degree_le s.card (raw_mem s rfl)

theorem entry_mem_span (p : Coord) : entry p ∈ spinSpan := by
  simpa [mon] using mon_mem ({p} : Multiset Coord)

theorem one_mem_span : (1 : FunSpace) ∈ spinSpan := by simpa [mon] using mon_mem 0

theorem mul_mem_span {f k : FunSpace} (hf : f ∈ spinSpan) (hk : k ∈ spinSpan) : f*k ∈ spinSpan := by
  rw [spinSpan_eq_monSpan] at hf hk ⊢
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span monSpan (Set.range mon) (Set.range mon)
    (LinearMap.mul ℂ FunSpace) _ f k hf hk
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  change mon a * mon b ∈ monSpan
  have h : mon a * mon b = mon (a+b) := by simp [mon]
  rw [h]; exact Submodule.subset_span ⟨_,rfl⟩

private theorem adj (g : SU2) : g.valᴴ = g.val.adjugate := by
  have hu : g.valᴴ * g.val = 1 := Matrix.mem_unitaryGroup_iff'.mp g.property.1
  have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  have ha := Matrix.mul_adjugate g.val
  rw [hdet,one_smul] at ha
  calc
    _ = g.valᴴ * (g.val * g.val.adjugate) := by rw [ha,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]

/-- The determinant and unitarity replace conjugate entries by ordinary ones. -/
theorem star_entry (p : Coord) :
    star (entry p) = (if p.1 = p.2 then (1 : ℂ) else -1) • entry (p.1.rev,p.2.rev) := by
  ext g
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M p.2 p.1) (adj g)
  rw [Matrix.adjugate_fin_two] at h
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;> simpa [entry,Matrix.conjTranspose_apply] using h

theorem star_mem_span {f : FunSpace} (hf : f ∈ spinSpan) : star f ∈ spinSpan := by
  rw [spinSpan_eq_monSpan] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
      obtain ⟨s,rfl⟩ := h
      induction s using Multiset.induction_on with
      | empty => simpa [mon] using one_mem_span
      | cons p s ih =>
        have hp : star (entry p) ∈ spinSpan := by rw [star_entry]; exact spinSpan.smul_mem _ (entry_mem_span _)
        have eq : mon (p ::ₘ s) = entry p * mon s := by simp [mon]
        rw [eq,star_mul]; exact mul_mem_span ih hp
  | zero => simpa using spinSpan.zero_mem
  | add f k _ _ ih jh => simpa only [star_add] using spinSpan.add_mem ih jh
  | smul a f _ ih => simpa only [star_smul] using spinSpan.smul_mem (star a) ih

def spinAlgebra : StarSubalgebra ℂ FunSpace where
  carrier := spinSpan
  zero_mem' := spinSpan.zero_mem
  add_mem' := spinSpan.add_mem
  one_mem' := one_mem_span
  mul_mem' := mul_mem_span
  algebraMap_mem' r := by simpa [Algebra.algebraMap_eq_smul_one] using spinSpan.smul_mem r one_mem_span
  star_mem' := star_mem_span

theorem single_spin_dense : Dense (spinSpan : Set FunSpace) := by
  change Dense (spinAlgebra : Set FunSpace)
  have hs : spinAlgebra.SeparatesPoints := by
    intro x y h
    have he : ∃ i j, x.val i j ≠ y.val i j := by
      by_contra! f; exact h (Subtype.ext (Matrix.ext f))
    obtain ⟨i,j,hh⟩ := he
    exact ⟨_,⟨entry (i,j),entry_mem_span _,rfl⟩,hh⟩
  rw [dense_iff_closure_eq,← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
  rfl

#print axioms spinSpan_eq_monSpan
#print axioms star_entry
#print axioms single_spin_dense
end LQG.Kinematics.Graph.Spin.PW
