import Std

/-! Finite exact charge and root algebra of two actual covariant LQG
electrovac effective metrics (Yang--Zhang--Ma I/II).
The geometric wave and horizon arguments are analytical. -/
namespace LQG.Phenomenology.CovariantElectrovacAretakisCharges
open Std Lean.Grind

def row30 (j0 : Rat) := -12*j0
def row31 (j0 j1 : Rat) := 22*j0-10*j1
def row32 (j0 j1 j2 : Rat) := -56*j0+32*j1-6*j2
def row33I (k j0 j1 j2 : Rat) :=
  -24*k*j0+168*j0+24*k*j1-96*j1+18*j2
def row33II (k j0 j1 j2 : Rat) :=
  4*k*j0+168*j0+8*k*j1-96*j1+18*j2

theorem ell3_charge_I (k j0 j1 j2 : Rat) :
    row33I k j0 j1 j2+3*row32 j0 j1 j2+
      (12*k/5)*row31 j0 j1+(12*k/5)*row30 j0=0 := by
  simp only [row33I,row32,row31,row30]
  grind

theorem ell3_charge_II (k j0 j1 j2 : Rat) :
    row33II k j0 j1 j2+3*row32 j0 j1 j2+
      (4*k/5)*row31 j0 j1+(9*k/5)*row30 j0=0 := by
  simp only [row33II,row32,row31,row30]
  grind

def row40 (j0 : Rat) := -20*j0
def row41 (j0 j1 : Rat) := 38*j0-18*j1
def row42 (j0 j1 j2 : Rat) := -104*j0+64*j1-14*j2
def row43I (k j0 j1 j2 j3 : Rat) :=
  -24*k*j0+360*j0+24*k*j1-240*j1+66*j2-8*j3
def row44I (k j0 j1 j2 j3 : Rat) :=
  816*k*j0-1440*j0-816*k*j1+960*j1+120*k*j2-264*j2+32*j3
def row43II (k j0 j1 j2 j3 : Rat) :=
  20*k*j0+360*j0+8*k*j1-240*j1+66*j2-8*j3
def row44II (k j0 j1 j2 j3 : Rat) :=
  -272*k*j0-1440*j0-160*k*j1+960*j1+40*k*j2-264*j2+32*j3

theorem ell4_charge_I (k j0 j1 j2 j3 : Rat) :
    row44I k j0 j1 j2 j3+4*row43I k j0 j1 j2 j3+
    (60*k/7)*row42 j0 j1 j2-(200*k/21)*row41 j0 j1-
    (80*k/3)*row40 j0=0 := by
  simp only [row44I,row43I,row42,row41,row40]
  grind

theorem ell4_charge_II (k j0 j1 j2 j3 : Rat) :
    row44II k j0 j1 j2 j3+4*row43II k j0 j1 j2 j3+
    (20*k/7)*row42 j0 j1 j2+(64*k/21)*row41 j0 j1-
    (56*k/3)*row40 j0=0 := by
  simp only [row44II,row43II,row42,row41,row40]
  grind

theorem outer_horizon_resonance (ell : Rat) :
    ell*(ell+1)-ell*(ell+1)=0 := by grind

theorem next_outer_horizon_coefficient (ell : Rat) :
    (ell+1)*(ell+2)-ell*(ell+1)=2*(ell+1) := by grind

theorem interior_double_root_classical_factor
    (r m q2 : Rat) (h : r*r-3*m*r+2*q2=0) :
    2*(r*r-2*m*r+q2)=r*(r-m) := by grind

theorem interior_threshold_curvature (r m z2 Fpp : Rat)
    (ht : z2*(m-r)=2*r^3)
    (hf : r^6*Fpp= -z2*(m-r)*(3*m-2*r)) :
    r^6*Fpp= -2*r^3*(3*m-2*r) := by grind

theorem interior_no_higher_resonance (n L a : Rat)
    (ha : a>0) (hn : n>0) (hl : L≥0) :
    -a*n*(n+1)-L<0 := by
  have h1 : 0<n+1 := by grind
  have hp := OrderedRing.mul_pos (OrderedRing.mul_pos ha hn) h1
  grind

end LQG.Phenomenology.CovariantElectrovacAretakisCharges
#print axioms LQG.Phenomenology.CovariantElectrovacAretakisCharges.ell3_charge_I
#print axioms LQG.Phenomenology.CovariantElectrovacAretakisCharges.ell4_charge_II
#print axioms LQG.Phenomenology.CovariantElectrovacAretakisCharges.interior_no_higher_resonance
