import LQG.Continuum.EPRLBulkGeometricPencil
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Actual 24 native flags, 120 tetrahedron incidences on one primitive
cube; duplicates are physical gluing incidences sharing their
literal vertex masks. A spanning tree of genuine triangle overlaps
anchors every local dilation to the pinned chosen flag. -/
noncomputable section
namespace LQG.Continuum.EPRLNativeShapePropagation
open LQG.Continuum.EPRLBulkGeometricPencil
abbrev Vertex := Fin 16
abbrev Tet := Fin 120
abbrev Rod := Vertex × Vertex
def flags := certificates.map Prod.fst
def tet (i:Tet) : Finset Vertex :=
  ((vertices flags[i.val/5]!).eraseIdx (i.val%5)).map (fun x=>Fin.ofNat 16 x) |>.toFinset
abbrev validRod (i:Tet) (e:Rod) : Prop := e.1<e.2 ∧ e.1∈tet i ∧ e.2∈tet i
def parents : List Nat := [0,0,0,0,0,0,1,2,0,3,0,1,0,2,2,10,11,2,2,13,5,6,2,2,7,17,17,2,2,17,0,0,1,1,1,5,1,6,1,6,30,1,1,32,32,40,41,32,32,43,35,6,6,32,37,47,51,32,32,47,10,1,1,11,11,15,11,62,11,16,41,1,1,41,41,46,41,62,41,46,67,17,62,62,67,77,47,62,62,77,20,6,6,23,21,25,17,17,23,26,51,6,6,51,51,56,51,92,51,56,81,17,17,92,81,107,47,92,92,107]
def depths : List Nat := [0,1,1,1,1,1,2,2,1,2,1,2,1,2,2,2,3,2,2,3,2,3,2,2,3,3,3,2,2,3,1,1,2,2,2,2,2,3,2,3,2,2,2,3,3,3,3,3,3,4,3,3,3,3,4,4,4,3,3,4,2,2,2,3,3,3,3,3,3,4,3,2,2,3,3,4,3,3,3,4,4,3,3,3,4,4,4,3,3,4,3,3,3,3,4,4,3,3,3,4,4,3,3,4,4,5,4,4,4,5,4,3,3,4,4,5,4,4,4,5]
def shared : List (Nat × Nat) := [(1,3),(3,7),(1,7),(1,3),(1,3),(1,3),(0,3),(0,1),(1,3),(0,1),(1,7),(0,7),(1,7),(0,1),(0,1),(1,5),(0,5),(0,1),(0,1),(0,1),(1,11),(0,11),(0,1),(0,1),(0,1),(1,13),(0,13),(0,1),(0,1),(0,1),(3,7),(3,7),(0,7),(0,3),(0,3),(3,11),(0,3),(0,11),(0,3),(0,3),(2,7),(0,7),(0,7),(0,2),(0,2),(2,6),(0,6),(0,2),(0,2),(0,2),(2,11),(0,11),(0,11),(0,2),(0,2),(2,14),(0,10),(0,2),(0,2),(0,2),(5,7),(0,7),(0,7),(0,5),(0,5),(5,13),(0,5),(0,4),(0,5),(0,5),(6,7),(0,7),(0,7),(0,6),(0,6),(6,14),(0,6),(0,4),(0,6),(0,6),(4,13),(0,13),(0,4),(0,4),(0,4),(4,14),(0,14),(0,4),(0,4),(0,4),(9,11),(0,11),(0,11),(0,9),(0,9),(9,13),(0,13),(0,13),(0,9),(0,9),(10,11),(0,11),(0,11),(0,10),(0,10),(10,14),(0,10),(0,8),(0,10),(0,10),(12,13),(0,13),(0,13),(0,8),(0,12),(8,14),(0,14),(0,8),(0,8),(0,8)]
def parent (i:Tet) : Tet := Fin.ofNat 120 parents[i.val]!
def depth (i:Tet) : ℕ := depths[i.val]!
def sharedRod (i:Tet) : Rod := (Fin.ofNat 16 shared[i.val]!.1,Fin.ofNat 16 shared[i.val]!.2)
def anchor : Rod := (1,3)
def lengthSq (e:Rod) : ℝ := (sq (e.2.val-e.1.val):ℝ)/324

/-- Exact finite geometry of a genuine local connected spanning
tree, not an assumed abstract graph connectedness premise. -/
theorem physical_tree : ∀ i:Tet, i≠0 →
    depth (parent i)<depth i ∧ (tet i∩tet (parent i)).card≥3 ∧
    validRod i (sharedRod i) ∧ validRod (parent i) (sharedRod i) := by
  decide +kernel
theorem anchor_valid : validRod 0 anchor := by decide +kernel
theorem uniform_depth : ∀ i:Tet,depth i≤5 := by decide +kernel
theorem depth_zero : depth 0=0 := by decide +kernel
theorem referenceSq_bounds (e:Rod) (h:e.1<e.2) : 1≤lengthSq e ∧ lengthSq e≤300 := by
  change e.1.val<e.2.val at h
  have h1 : 1≤e.2.val-e.1.val := by omega
  have h2 : e.2.val-e.1.val≤15 := by omega
  unfold lengthSq
  generalize hn:e.2.val-e.1.val=k at h1 h2 ⊢
  interval_cases k <;> norm_num [EPRLBulkGeometricPencil.sq,bm]

/-- Quantitative actual shape-scale propagation within the original
primitive cube, from one selected physical flag. Complex amplitudes
are allowed, as required by the subsequent Bloch argument; every
shared rod is a genuine common geometric edge. -/
theorem anchored_native_shape (σ:Tet→ℂ) (x:Rod→ℂ) (ε:ℝ) (hε:0≤ε)
    (hanchor:x anchor=0)
    (hshape:∀ i e,validRod i e→‖x e-σ i*(lengthSq e:ℂ)‖≤ε) :
    (∀ i,‖σ i‖≤11*ε) ∧ (∀ i e,validRod i e→‖x e‖≤3301*ε) := by
  have hA := hshape 0 anchor anchor_valid
  have hℓA := (referenceSq_bounds anchor anchor_valid.1).1
  rw [hanchor,zero_sub,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hA
  have hσ0 : ‖σ 0‖≤ε := (le_mul_of_one_le_right (norm_nonneg _) hℓA).trans hA
  have hstep (i:Tet) (hi:i≠0) : ‖σ i-σ (parent i)‖≤2*ε := by
    obtain ⟨_,_,h1,h2⟩:=physical_tree i hi
    let e:=sharedRod i
    have hℓ := (referenceSq_bounds e h1.1).1
    have hp := hshape i e h1
    have hq := hshape (parent i) e h2
    have he : (σ i-σ (parent i))*(lengthSq e:ℂ)=
      -(x e-σ i*(lengthSq e:ℂ))+(x e-σ (parent i)*(lengthSq e:ℂ)) := by ring
    have hh : ‖(σ i-σ (parent i))*(lengthSq e:ℂ)‖≤2*ε := by
      rw [he]
      exact (norm_add_le _ _).trans ((by rw [norm_neg];exact add_le_add hp hq : _≤ε+ε).trans_eq (by ring))
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)] at hh
    exact (le_mul_of_one_le_right (norm_nonneg _) hℓ).trans hh
  have hbd : ∀ n:ℕ,∀ i:Tet,depth i=n→‖σ i‖≤(2*(n:ℝ)+1)*ε := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hn
      by_cases hi:i=0
      · subst i
        have hn0 : n=0 := hn.symm.trans depth_zero
        subst n
        simpa [depth_zero] using hσ0
      · have hlt := (physical_tree i hi).1
        have hp := ih (depth (parent i)) (by omega) (parent i) rfl
        have hprev : (depth (parent i):ℝ)+1≤(n:ℝ) := by
          have hh : depth (parent i)+1≤n := by omega
          exact_mod_cast hh
        calc
          ‖σ i‖=‖(σ i-σ (parent i))+σ (parent i)‖ := by rw [sub_add_cancel]
          _≤‖σ i-σ (parent i)‖+‖σ (parent i)‖ := norm_add_le _ _
          _≤2*ε+(2*(depth (parent i):ℝ)+1)*ε := add_le_add (hstep i hi) hp
          _≤_ := by nlinarith [mul_le_mul_of_nonneg_right hprev hε]
  have hall (i:Tet) : ‖σ i‖≤11*ε := by
    have hN : (depth i:ℝ)≤5 := by exact_mod_cast uniform_depth i
    exact (hbd (depth i) i rfl).trans (mul_le_mul_of_nonneg_right (by linarith) hε)
  refine ⟨hall,?_⟩
  intro i e hi
  have hℓ:=referenceSq_bounds e hi.1
  have hh:=hshape i e hi
  calc
    ‖x e‖=‖(x e-σ i*(lengthSq e:ℂ))+σ i*(lengthSq e:ℂ)‖ := by rw [sub_add_cancel]
    _≤‖x e-σ i*(lengthSq e:ℂ)‖+‖σ i*(lengthSq e:ℂ)‖ := norm_add_le _ _
    _≤ε+(11*ε)*300 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith [hℓ.1])]
      exact add_le_add hh (mul_le_mul (hall i) hℓ.2 (by linarith [hℓ.1]) (by positivity))
    _=_ := by ring

#print axioms physical_tree
#print axioms anchored_native_shape
end LQG.Continuum.EPRLNativeShapePropagation
