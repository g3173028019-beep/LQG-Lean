import LQG.Continuum.TwistRealization
import LQG.Continuum.PeriodicTwist
/-! Every Pfaffian-zero twist really occurs in periodic SU(2) lattice
link fields of *each* side length. Construct a link field, evaluate its
face words and measured signed flux; no independent assignment of faces. -/
noncomputable section
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube
def seams {l:ℕ} (v:Dir→Plane):Assignment l:=fun x i=>if x i=0 then matrixOf (v i) else 1

theorem seam_evaluation {l:ℕ} (v:Dir→Plane) (x:Lattice l) (i j:Dir) (h:i≠j):
    evaluate (seams v) x i j =
      phase (if x i=0 ∧ x j=0 then omega (v i) (v j) else 0):=by
  unfold evaluate square seams
  rw [next_other x h,next_other x h.symm]
  by_cases hi:x i=0 <;> by_cases hj:x j=0
  · simp only [if_pos hi,if_pos hj,if_pos (And.intro hi hj)]
    exact (mul_inv_eq_iff_eq_mul).mpr (word_sign (v i) (v j))
  · simp [hi,hj]
  · simp [hi,hj]
  · simp [hi,hj]
theorem mark_phase (b:F):(bitCount (negative (phase b)):F)=b:=by
  rcases binary b with rfl|rfl <;> simp [negative_center,bitCount]
theorem seam_mark {l:ℕ} (v:Dir→Plane) (x:Lattice l) (i j:Dir) (h:i≠j):
    bitFace (seams v) x i j = if x i=0 ∧ x j=0 then omega (v i) (v j) else 0:=by
  unfold bitFace;rw [seam_evaluation _ _ _ _ h,mark_phase]
theorem seams_centered (l:ℕ) (v:Dir→Plane):centeredLinks (seams (l:=l) v):=by
  intro x i j
  by_cases h:i=j
  · subst j
    have he:evaluate (seams v) x i i=1:=by simp [evaluate,square]
    rw [he,bitFace,he];simp [negative_center,bitCount]
  · rw [seam_mark _ _ _ _ h,seam_evaluation _ _ _ _ h]

private theorem seam_at_origin (l:ℕ) {x:ℕ} (h:x<l+1):((x:Cycle l)=0 ↔ x=0):=by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun hd=>Nat.eq_zero_of_dvd_of_lt hd h,fun hh=>by simp [hh]⟩
theorem seam_flux {l:ℕ} (v:Dir→Plane) (i j:Dir) (h:i≠j):
    flux (seams (l:=l) v) i j=omega (v i) (v j):=by
  have he (x y:ℕ):bitFace (seams v) (grid l i j x y) i j =
      if (x:Cycle l)=0 ∧ (y:Cycle l)=0 then omega (v i) (v j) else 0:=by
    rw [seam_mark _ _ _ _ h]
    simp [grid,ray,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h.symm]
  unfold flux rectangleFlux rowFlux
  simp_rw [he]
  have hrow (y:ℕ): (∑ x∈Finset.range (l+1),
      if (x:Cycle l)=0 ∧ (y:Cycle l)=0 then omega (v i) (v j) else 0)=
      (if (y:Cycle l)=0 then omega (v i) (v j) else 0):=by
    rw [Finset.sum_eq_single 0];simp
    · intro z hz hn;rw [if_neg (fun hc=>hn ((seam_at_origin l (Finset.mem_range.mp hz)).mp hc.1))]
    · simp
  simp_rw [hrow]
  rw [Finset.sum_eq_single 0];simp
  · intro z hz hn;rw [if_neg (fun hc=>hn ((seam_at_origin l (Finset.mem_range.mp hz)).mp hc))]
  · simp
theorem all_sectors_iff (l:ℕ) (a b c d e f:F):
    (∃U:Assignment l,centeredLinks U ∧ flux U 0 1=a ∧ flux U 0 2=b ∧ flux U 0 3=c ∧
      flux U 1 2=d ∧ flux U 1 3=e ∧ flux U 2 3=f) ↔ pf a b c d e f=0:=by
  constructor
  · rintro ⟨U,h,rfl,rfl,rfl,rfl,rfl,rfl⟩;exact periodic_twist_selection h
  · intro hp;let v:=chart a b c d e f
    obtain ⟨p,q,r,s,t,w⟩:takesValues omega v a b c d e f:=chart_ok _ _ _ _ _ _ hp
    exact ⟨seams v,seams_centered _ _,(seam_flux _ _ _ (by decide)).trans p,
      (seam_flux _ _ _ (by decide)).trans q,(seam_flux _ _ _ (by decide)).trans r,
      (seam_flux _ _ _ (by decide)).trans s,(seam_flux _ _ _ (by decide)).trans t,
      (seam_flux _ _ _ (by decide)).trans w⟩
#print axioms seams_centered
#print axioms all_sectors_iff
end LQG.Continuum.Sheet.Twist
