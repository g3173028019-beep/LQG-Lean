import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Actual full rectangular three-dimensional reflection cut.
The diagonal direction is X=j+k; i,l are unchanged. Each square
flux is the sum mod 2 of its two true triangle colours.
The square variables below are single shared physical faces, not
two independently summed copies. No all-even-size assumption. -/
namespace LQG.SpinFoam.RepairNativeReflectionParity
open Finset
abbrev Parity := ZMod 2
def black (i l : ℕ) : Parity := (i:Parity)+(l:Parity)

lemma two_zero (a : Parity) : a+a=0 := by
  have h : (2:Parity)=0 := by decide
  rw [←two_mul,h,zero_mul]

lemma black_i (i l : ℕ) : black (i+1) l=1+black i l := by
  unfold black
  push_cast
  ring
lemma black_l (i l : ℕ) : black i (l+1)=1+black i l := by
  unfold black
  push_cast
  ring

lemma alternating_line (m : ℕ) (b F : ℕ→Parity)
    (hb : ∀ i,b (i+1)=1+b i) :
    (∑ i ∈ range m,b i*(F i+F (i+1))) =
      (∑ i ∈ range m,F i)+(1+b m)*F m+(1+b 0)*F 0 := by
  induction m with
  | zero => simp [two_zero]
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ,hb]
    have h2 := two_zero (1:Parity)
    have hb2 := two_zero (b m * F m)
    calc
      _ = (∑ i ∈ range m,F i)+F m+(b m*F m+b m*F m) +
          b m*F (m+1)+(1+b 0)*F 0 := by ring
      _ = _ := by
        rw [hb2,←add_assoc (1:Parity) 1 (b m),h2,zero_add]
        ring

lemma ordinary_line (m : ℕ) (F : ℕ→Parity) :
    (∑ i ∈ range m,(F i+F (i+1)))=F 0+F m := by
  induction m with
  | zero => simp [two_zero]
  | succ m ih =>
    rw [sum_range_succ,ih]
    calc
      _ = F 0+(F m+F m)+F (m+1) := by ring
      _ = _ := by rw [two_zero,add_zero]

/-- One actual cut cube has two square faces perpendicular to each
of the three directions; its six tetrahedron Gauss parities give
this sum zero. -/
def cubeFlux (X I L : ℕ→ℕ→ℕ→Parity) (r i l : ℕ) : Parity :=
  (X r i l+X (r+1) i l)+(I r i l+I r (i+1) l)+(L r i l+L r i (l+1))

/-- Arbitrarily large actual cut: the product of complementary
triangle signs on all transverse internal i,l squares is +1.
Exterior square fluxes are zero, including dimension-one cuts;
X squares cancel because the black coloring is constant along X. -/
theorem complete_cut_parity (nr ni nl : ℕ) (X I L : ℕ→ℕ→ℕ→Parity)
    (Xlo : ∀ i l,X 0 i l=0) (Xhi : ∀ i l,X nr i l=0)
    (Ilo : ∀ r l,I r 0 l=0) (Ihi : ∀ r l,I r ni l=0)
    (Llo : ∀ r i,L r i 0=0) (Lhi : ∀ r i,L r i nl=0)
    (gauss : ∀ r<nr,∀ i<ni,∀ l<nl,cubeFlux X I L r i l=0) :
    (∑ r ∈ range nr,∑ i ∈ range ni,∑ l ∈ range nl,
      (I r i l+L r i l))=0 := by
  have hblack : (∑ r ∈ range nr,∑ i ∈ range ni,∑ l ∈ range nl,
      black i l*cubeFlux X I L r i l)=0 := by
    apply sum_eq_zero
    intro r hr
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro l hl
    rw [gauss r (mem_range.mp hr) i (mem_range.mp hi) l (mem_range.mp hl),mul_zero]
  have hx : (∑ r ∈ range nr,∑ i ∈ range ni,∑ l ∈ range nl,
      black i l*(X r i l+X (r+1) i l))=0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    rw [sum_comm]
    apply sum_eq_zero
    intro l _
    rw [←mul_sum,ordinary_line,Xlo,Xhi]
    simp
  have hI : (∑ r ∈ range nr,∑ i ∈ range ni,∑ l ∈ range nl,
      black i l*(I r i l+I r (i+1) l)) =
      ∑ r ∈ range nr,∑ i ∈ range ni,∑ l ∈ range nl,I r i l := by
    apply sum_congr rfl
    intro r _
    rw [sum_comm (s:=range ni),sum_comm (s:=range ni)]
    apply sum_congr rfl
    intro l _
    rw [alternating_line ni (fun i=>black i l) (fun i=>I r i l) (fun i=>black_i i l)]
    simp [Ilo,Ihi]
  have hL : (∑ r ∈ range nr,∑ i ∈ range ni,∑ l ∈ range nl,
      black i l*(L r i l+L r i (l+1))) =
      ∑ r ∈ range nr,∑ i ∈ range ni,∑ l ∈ range nl,L r i l := by
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro i _
    rw [alternating_line nl (fun l=>black i l) (fun l=>L r i l) (fun l=>black_l i l)]
    simp [Llo,Lhi]
  unfold cubeFlux at hblack
  simp_rw [mul_add,sum_add_distrib] at hblack
  simp_rw [mul_add,sum_add_distrib] at hx hI hL
  rw [hx,hI,hL,zero_add] at hblack
  simpa only [sum_add_distrib] using hblack

#print axioms alternating_line
#print axioms complete_cut_parity
end LQG.SpinFoam.RepairNativeReflectionParity
