import Init.Grind
/-! Exact even-spin face source and four-character projector of the
    improved cosmological model. No numerical trigonometry or assumption
    about a nonzero full amplitude is used. -/
namespace LQG.Continuum.IntrinsicLambdaFacePoisson

abbrev Gaussian := Rat × Rat

def quarter (m : Nat) (z : Gaussian) : Gaussian :=
  match m % 4 with
  | 0 => z
  | 1 => (-z.2,z.1)
  | 2 => (-z.1,-z.2)
  | _ => (z.2,-z.1)

def add4 (a b c d : Gaussian) : Gaussian :=
  (a.1+b.1+c.1+d.1,a.2+b.2+c.2+d.2)

def coset (q : Nat) (a b c d : Gaussian) :=
  add4 a (quarter q b) (quarter (2*q) c) (quarter (3*q) d)

theorem four_fine_cosets_recover_exact_projector (a b c d : Gaussian) :
  add4 (coset 0 a b c d) (coset 1 a b c d)
    (coset 2 a b c d) (coset 3 a b c d) = (4*a.1,4*a.2) := by
  apply Prod.ext <;> simp [add4,coset,quarter] <;> grind

theorem source_is_identity_on_actual_face (r : Nat) (z : Gaussian) :
  quarter (4*r) z = z := by
  have h : (4*r)%4=0 := by omega
  simp [quarter,h]

theorem marked_source_changes_unprojected_offset (r : Nat) :
  quarter (4*r+1) (1,0) = (0,1) := by
  have h : (4*r+1)%4=1 := by omega
  simp [quarter,h]

def sumG : List Gaussian → Gaussian
  | [] => (0,0)
  | a::t => (a.1+(sumG t).1,a.2+(sumG t).2)

theorem full_finite_sum_invariance (rs : List Nat) (weight : Nat → Gaussian) :
  sumG (rs.map (fun r => quarter (4*r) (weight r))) =
  sumG (rs.map weight) := by simp [source_is_identity_on_actual_face]

theorem coarse_versus_fine_size (N : Nat) :
  4*(2*N)=8*N ∧ 2*(2*N)=4*N := by omega

/-- Nonzero Fourier harmonics that an ordinary positive p=2 face can
contain after one first-alias insertion. None is zero modulo the fine
grid, whereas the inserted character is identically one on even j. -/
theorem positive_face_harmonics (N : Nat) (h : 2 ≤ N) :
  (2*N-2)%(8*N)≠0 ∧ (2*N)%(8*N)≠0 ∧ (2*N+2)%(8*N)≠0 := by
  have h1 : 2*N-2<8*N := by omega
  have h2 : 2*N<8*N := by omega
  have h3 : 2*N+2<8*N := by omega
  rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3]
  omega

theorem native_unforced_geometry (n u : Int)
  (deficit sign : Rat) (hs : sign≠0) :
  (sign*deficit=0 ∧ u-4*n=0) ↔ deficit=0 ∧ u=4*n := by
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨by grind,by omega⟩
  · rintro ⟨hx,hy⟩
    simp [hx,hy]

theorem honest_identity_source_relabels (u n : Int) :
  u=4*n ↔ (u-1)+1=4*n := by omega

theorem fine_source_losses (u n : Int) : 4*u+1 ≠ 4*n := by omega

theorem exact_branches (u : Int) :
  u % 4=0 ∨ u % 4=1 ∨ u % 4=2 ∨ u % 4=3 := by omega

#print axioms four_fine_cosets_recover_exact_projector
#print axioms positive_face_harmonics
end LQG.Continuum.IntrinsicLambdaFacePoisson
