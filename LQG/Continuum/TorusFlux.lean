import LQG.Continuum.CenterCochain
/-! Explicit center sector of a periodic four-dimensional hypercubic lattice.
Two noncommuting SU(2) seam holonomies provide a globally periodic field:
there is one negative xy plaquette in each fixed (z,w) slice, all other
positively oriented plaquettes are exactly the identity. -/
noncomputable section
namespace LQG.Continuum.Sheet
open LQG.Kinematics.Graph LQG.Continuum.Cube MatrixClass Matrix
abbrev Cycle (l:ℕ) := ZMod (l+1)
abbrev Lattice (l:ℕ) := Dir→Cycle l

def qI:SU2:=Lightlike.SU2.torus Complex.I (by simp)
def qJ:SU2:=su2OfColumn 0 1 (by simp)

theorem quaternion_swap : qI*qJ=Lightlike.SU2.negOne*(qJ*qI) :=by
  apply Subtype.ext
  let D:Matrix (Fin 2) (Fin 2) ℂ:=diagonal ![Complex.I,star Complex.I]
  let J:Matrix (Fin 2) (Fin 2) ℂ:=!![0,-starRingEnd ℂ 1;1,starRingEnd ℂ 0]
  change D*J=Lightlike.SU2.negOne.val*(J*D)
  rw [Lightlike.SU2.negOne_coe];ext i j;fin_cases i <;> fin_cases j <;>
    simp [D,J,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem quaternion_square : square qI qJ qJ qI=Lightlike.SU2.negOne :=by
  unfold square;rw [quaternion_swap];group

def next {l:ℕ} (x:Lattice l) (i:Dir):Lattice l := x+Pi.single i 1
def links {l:ℕ} (x:Lattice l) (i:Dir):SU2 :=
  if i=0 ∧ x 0=0 then qI else if i=1 ∧ x 1=0 then qJ else 1
def plaquette {l:ℕ} (x:Lattice l) (i j:Dir):SU2 :=
  square (links x i) (links (next x i) j) (links x j) (links (next x j) i)

theorem next_other {l:ℕ} (x:Lattice l) {i j:Dir} (h:i≠j) : next x i j=x j :=by
  simp [next,Pi.single_eq_of_ne h.symm]
theorem other_link {l:ℕ} (x:Lattice l) {i j:Dir} (h:i≠j) : links (next x i) j=links x j :=by
  by_cases hj:j=0
  · subst j;simp [links,next_other x h]
  by_cases hj':j=1
  · subst j;simp [links,next_other x h]
  · simp [links,hj,hj']

theorem actual_word {l:ℕ} (x:Lattice l) {i j:Dir} (h:i≠j) :
    plaquette x i j=square (links x i) (links x j) (links x j) (links x i) :=by
  simp [plaquette,other_link x h,other_link x h.symm]

theorem seam_plaquette {l:ℕ} (x:Lattice l) : plaquette x 0 1 =
    if x 0=0 ∧ x 1=0 then Lightlike.SU2.negOne else 1 :=by
  rw [actual_word x (by decide : (0:Dir)≠1)]
  have h01:(0:Dir)≠1:=by decide
  have h10:(1:Dir)≠0:=by decide
  by_cases hx:x 0=0
  · by_cases hy:x 1=0
    · simpa [links,hx,hy,h01,h10] using quaternion_square
    · simp [links,hx,hy,h01,h10,square]
  · by_cases hy:x 1=0 <;> simp [links,hx,hy,h01,h10,square]
theorem other_plane {l:ℕ} (x:Lattice l) {i j:Dir} (h:i<j) (ho:¬(i=0 ∧ j=1)) :
    plaquette x i j=1 :=by
  have hj0:j≠0:=by intro hj;subst j;exact Nat.not_lt_zero i.val h
  have hj1:j≠1:=by
    intro hj;apply ho;refine ⟨Fin.ext ?_,hj⟩
    rw [hj] at h;have hh:i.val<1:=h;change i.val=0;omega
  rw [actual_word x h.ne]
  have e:links x j=1:=by simp [links,hj0,hj1]
  simp [e,square]

def site {l:ℕ} (x y z w:Cycle l):Lattice l:=![x,y,z,w]
def seamFlux {l:ℕ} (x:Lattice l) (i j:Dir):ZMod 2:=
  bitCount (negative (plaquette x i j))
theorem negative_center : negative Lightlike.SU2.negOne=true ∧ negative (1:SU2)=false :=by
  simp [negative,su2HalfTr,Lightlike.SU2.negOne_coe]
theorem sheet_flux {l:ℕ} (x y z w:Cycle l) :
    seamFlux (site x y z w) 0 1 = if x=0 ∧ y=0 then 1 else 0 :=by
  unfold seamFlux;rw [seam_plaquette]
  by_cases hx:x=0 <;> by_cases hy:y=0 <;> simp [site,hx,hy,negative_center,bitCount]

theorem odd_flux {l:ℕ} (z w:Cycle l):
    ∑ x:Cycle l, ∑ y:Cycle l, seamFlux (site x y z w) 0 1 = 1 :=by
  simp_rw [sheet_flux]
  classical
  simp [ite_and]

/-- An arbitrary periodic Z₂-valued link assignment on a fixed xy slice. -/
def curl {l:ℕ} (u v:Cycle l→Cycle l→ZMod 2) (x y:Cycle l):ZMod 2 :=
  u x y + v (x+1) y - u x (y+1) - v x y
theorem sum_curl {l:ℕ} (u v:Cycle l→Cycle l→ZMod 2) :
    ∑ x:Cycle l, ∑ y:Cycle l,curl u v x y=0 :=by
  have translate (f:Cycle l→ZMod 2) :
      (∑ x:Cycle l, f (x+1))=∑ x:Cycle l,f x :=Equiv.sum_comp (Equiv.addRight (1:Cycle l)) f
  simp only [curl,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp_rw [translate (u _)]
  rw [translate (fun x=>∑ y:Cycle l,v x y)]
  abel

theorem not_exact {l:ℕ} (z w:Cycle l) :
    ¬∃ u v:Cycle l→Cycle l→ZMod 2,∀ x y, seamFlux (site x y z w) 0 1=curl u v x y :=by
  rintro ⟨u,v,h⟩
  have he:=odd_flux z w
  simp_rw [h] at he;rw [sum_curl] at he;exact zero_ne_one he
#print axioms quaternion_square
#print axioms seam_plaquette
#print axioms other_plane
#print axioms odd_flux
#print axioms not_exact
end LQG.Continuum.Sheet
