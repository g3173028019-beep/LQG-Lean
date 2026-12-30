import LQG.SpinFoam.DoubleTetrahedron

/-! A real state sum over one closed internal triangle. Fix all other spins
and the exterior boundary data of the two four-simplices. Four-valent Gauss
admissibility gives the exact finite support bound; this is not a numerical
cutoff or a convergence proof for foams containing an unbounded bubble. -/
namespace LQG.SpinFoam.Edge
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

def relabel (D : Boundary) (n : ℕ) : Boundary :=
  {D with twoSpin:=fun e=>if e=sharedFace then n else D.twoSpin e}

theorem local_update (D:Boundary) (n:ℕ) (i:Fin 4) : localSpins (relabel D n) i=if i=0 then n else localSpins D i := by
  have he : leg i=sharedFace ↔ i=0 := by constructor;intro h;exact (leg_index i).symm.trans ((congrArg sideIndex h).trans (leg_index 0));rintro rfl;rfl
  simp [localSpins,relabel,he]

theorem second_update (D:Boundary) (n:ℕ) (i:Fin 4) : secondSpins (relabel D n) i=if i=0 then n else secondSpins D i := by
  have H : ∀ i:Fin 4,secondLeg i=sharedFace ↔ i=0 := by decide
  simp [secondSpins,relabel,H]

theorem relabel_match (A B:Boundary) (n:ℕ) (h:localSpins A=localSpins B) :
    localSpins (relabel A n)=localSpins (relabel B n) := by funext i;simp only [local_update,h]
theorem second_match (A B:Boundary) (n:ℕ) (h:secondSpins A=secondSpins B) :
    secondSpins (relabel A n)=secondSpins (relabel B n) := by funext i;simp only [second_update,h]

def outerAtZero (D:Boundary) : ℕ := localSpins D 1+localSpins D 2+localSpins D 3

theorem relabel_total (D:Boundary) (n:ℕ) : (∑ i,localSpins (relabel D n) i)=n+outerAtZero D := by
  simp [Fin.sum_univ_four,local_update,outerAtZero,Nat.add_assoc]

theorem above_triangle_support (γ:ℝ) (D:Boundary) (c n:ℕ) (H:outerAtZero D<n) (uv:Directions×Directions) :
    doubleValue γ (relabel D n) c uv=0 := by
  apply polygon_forbids _ _ _ 0
  change (∑ i,localSpins (relabel D n) i)<2*localSpins (relabel D n) 0
  rw [relabel_total,local_update,if_pos rfl];omega

theorem parity_triangle_support (γ:ℝ) (D:Boundary) (c n:ℕ) (H:Odd (n+outerAtZero D)) (uv:Directions×Directions) :
    doubleValue γ (relabel D n) c uv=0 := by
  apply parity_forbids
  exact (relabel_total D n).symm ▸ H

/-- The default face amplitude is d_j=2j+1; the proof below works even
for arbitrary finite complex weights f(n) because the support is finite. -/
def triangleTerm (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B)
    (h1:secondSpins A=secondSpins B) (f:ℕ→ℂ) (n:ℕ) : ℂ :=
  f n*twoTetraSew γ (relabel A n) (relabel B n) ca cb (relabel_match A B n h0) (second_match A B n h1)

theorem term_vanishes (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B)
    (h1:secondSpins A=secondSpins B) (f:ℕ→ℂ) (n:ℕ) (hex:outerAtZero A<n ∨ Odd (n+outerAtZero A)) :
    triangleTerm γ A B ca cb h0 h1 f n=0 := by
  have hz (uv:Directions×Directions) : doubleValue γ (relabel A n) ca uv=0 := hex.elim
    (fun hn=>above_triangle_support γ A ca n hn uv) (fun hp=>parity_triangle_support γ A ca n hp uv)
  simp [triangleTerm,twoTetraSew,hz]

theorem internal_face_sum (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B)
    (h1:secondSpins A=secondSpins B) (f:ℕ→ℂ) :
    HasSum (triangleTerm γ A B ca cb h0 h1 f)
      (∑ n∈range (outerAtZero A+1),triangleTerm γ A B ca cb h0 h1 f n) := by
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  apply term_vanishes
  left;simp only [Finset.mem_range,not_lt] at hn;omega

theorem standard_face_state_sum (γ:ℝ) (A B:Boundary) (ca cb:ℕ) (h0:localSpins A=localSpins B)
    (h1:secondSpins A=secondSpins B) :
    (∑' n:ℕ,triangleTerm γ A B ca cb h0 h1 (fun n=>(n:ℂ)+1) n)=
      ∑ n∈range (outerAtZero A+1),triangleTerm γ A B ca cb h0 h1 (fun n=>(n:ℂ)+1) n :=
  (internal_face_sum ..).tsum_eq

#print axioms term_vanishes
#print axioms standard_face_state_sum
end
end LQG.SpinFoam.Edge
