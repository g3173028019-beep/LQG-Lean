import Init.Grind
/-! Complete geometrically reconstructed axial fifteen-edge Hessian
on a flat Lorentzian Freudenthal lattice (common volume removed).
The generator and its universal Schlaefli polynomial certificate are
in notes/continuum-regge-two-polarizations*.py. -/
namespace LQG.Continuum.ReggeTwoPolarizations
structure Edge where
  e1 : Rat := 0
  e2 : Rat := 0
  e3 : Rat := 0
  e4 : Rat := 0
  e5 : Rat := 0
  e6 : Rat := 0
  e7 : Rat := 0
  e8 : Rat := 0
  e9 : Rat := 0
  e10 : Rat := 0
  e11 : Rat := 0
  e12 : Rat := 0
  e13 : Rat := 0
  e14 : Rat := 0
  e15 : Rat := 0
def op (u t ti x xi : Rat) (v : Edge) : Edge where
  e1 := (6*u)*v.e1 + (2*u*xi+2*u*t)*v.e2 + (-2*u*xi-2*u)*v.e3 + (u*xi+u+u*t+u*t*x)*v.e4 + (-4*u)*v.e5 + (-u*xi-u*t)*v.e6 + (u*xi+u)*v.e7 + (u*xi+u+u*t+u*t*x)*v.e8 + (-4*u)*v.e9 + (-u*xi-u*t)*v.e10 + (u*xi+u)*v.e11 + (-u-u*t)*v.e12 + (2*u)*v.e13
  e2 := (2*u*ti+2*u*x)*v.e1 + (-2+4*u)*v.e2 + (-2*u*ti-2*u)*v.e3 + (u*ti-1-x+u*t*x)*v.e4 + (-u*ti-u*x)*v.e5 + (2-2*u)*v.e6 + (u*ti+u)*v.e7 + (u*ti-1-x+u*t*x)*v.e8 + (-u*ti-u*x)*v.e9 + (2-2*u)*v.e10 + (u*ti+u)*v.e11 + (1+x)*v.e12 + (-2)*v.e14
  e3 := (-2*u-2*u*x)*v.e1 + (-2*u-2*u*t)*v.e2 + (4*u)*v.e3 + (-u-u*t*x)*v.e4 + (u+u*x)*v.e5 + (u+u*t)*v.e6 + (-2*u)*v.e7 + (-u-u*t*x)*v.e8 + (u+u*x)*v.e9 + (u+u*t)*v.e10 + (-2*u)*v.e11
  e4 := (u*ti*xi+u*ti+u+u*x)*v.e1 + (u*ti*xi-xi-1+u*t)*v.e2 + (-u*ti*xi-u)*v.e3 + (-2+4*u)*v.e4 + (-2*u*ti-2*u)*v.e5 + (xi-u*xi+1-u)*v.e6 + (u*ti+u*xi)*v.e7 + (u*ti-xi-x+u*t)*v.e8 + (-u*ti-u)*v.e9 + (xi+1)*v.e10 + (2-2*u)*v.e12 + (u*ti+u)*v.e13 + (-xi-1)*v.e14
  e5 := (-4*u)*v.e1 + (-u*xi-u*t)*v.e2 + (u*xi+u)*v.e3 + (-2*u-2*u*t)*v.e4 + (4*u)*v.e5 + (u*xi+u*t)*v.e6 + (-u*xi-u)*v.e7 + (-u-u*t)*v.e8 + (2*u)*v.e9 + (u+u*t)*v.e12 + (-2*u)*v.e13
  e6 := (-u*ti-u*x)*v.e1 + (2-2*u)*v.e2 + (u*ti+u)*v.e3 + (1-u+x-u*x)*v.e4 + (u*ti+u*x)*v.e5 + (-2+2*u)*v.e6 + (-u*ti-u)*v.e7 + (1+x)*v.e8 + (-2)*v.e10 + (-1-x)*v.e12 + (2)*v.e14
  e7 := (u+u*x)*v.e1 + (u+u*t)*v.e2 + (-2*u)*v.e3 + (u*x+u*t)*v.e4 + (-u-u*x)*v.e5 + (-u-u*t)*v.e6 + (2*u)*v.e7
  e8 := (u*ti*xi+u*ti+u+u*x)*v.e1 + (u*ti*xi-xi-1+u*t)*v.e2 + (-u*ti*xi-u)*v.e3 + (u*ti-xi-x+u*t)*v.e4 + (-u*ti-u)*v.e5 + (xi+1)*v.e6 + (-2+4*u)*v.e8 + (-2*u*ti-2*u)*v.e9 + (xi-u*xi+1-u)*v.e10 + (u*ti+u*xi)*v.e11 + (2-2*u)*v.e12 + (u*ti+u)*v.e13 + (-xi-1)*v.e14
  e9 := (-4*u)*v.e1 + (-u*xi-u*t)*v.e2 + (u*xi+u)*v.e3 + (-u-u*t)*v.e4 + (2*u)*v.e5 + (-2*u-2*u*t)*v.e8 + (4*u)*v.e9 + (u*xi+u*t)*v.e10 + (-u*xi-u)*v.e11 + (u+u*t)*v.e12 + (-2*u)*v.e13
  e10 := (-u*ti-u*x)*v.e1 + (2-2*u)*v.e2 + (u*ti+u)*v.e3 + (1+x)*v.e4 + (-2)*v.e6 + (1-u+x-u*x)*v.e8 + (u*ti+u*x)*v.e9 + (-2+2*u)*v.e10 + (-u*ti-u)*v.e11 + (-1-x)*v.e12 + (2)*v.e14
  e11 := (u+u*x)*v.e1 + (u+u*t)*v.e2 + (-2*u)*v.e3 + (u*x+u*t)*v.e8 + (-u-u*x)*v.e9 + (-u-u*t)*v.e10 + (2*u)*v.e11
  e12 := (-u*ti-u)*v.e1 + (xi+1)*v.e2 + (2-2*u)*v.e4 + (u*ti+u)*v.e5 + (-xi-1)*v.e6 + (2-2*u)*v.e8 + (u*ti+u)*v.e9 + (-xi-1)*v.e10 + (-2+2*u)*v.e12 + (-u*ti-u)*v.e13 + (xi+1)*v.e14
  e13 := (2*u)*v.e1 + (u+u*t)*v.e4 + (-2*u)*v.e5 + (u+u*t)*v.e8 + (-2*u)*v.e9 + (-u-u*t)*v.e12 + (2*u)*v.e13
  e14 := (-2)*v.e2 + (-1-x)*v.e4 + (2)*v.e6 + (-1-x)*v.e8 + (2)*v.e10 + (1+x)*v.e12 + (-2)*v.e14
  e15 := 0

def pol (u t ti x xi : Rat) := u*(t+ti-2)-(x+xi-2)
def plus (t x : Rat) : Edge where
  e4 := 1
  e5 := (1+t)/2
  e6 := (1+x)/2
  e7 := (1+t*x)/2
  e8 := -1
  e9 := -(1+t)/2
  e10 := -(1+x)/2
  e11 := -(1+t*x)/2
def cross (t x : Rat) : Edge where
  e12 := 2
  e13 := 1+t
  e14 := 1+x
def plusOut (z : Rat) : Edge where
  e4 := -z
  e8 := z
def crossOut (z : Rat) : Edge where
  e4 := z
  e8 := z
  e12 := -z
set_option maxHeartbeats 650000 in
theorem all_plus_rows (u t ti x xi : Rat) (ht : t*ti=1) (hx : x*xi=1) :
  op u t ti x xi (plus t x)=plusOut (pol u t ti x xi) := by
  simp only [op,plus,plusOut,pol]
  congr 1 <;> grind
set_option maxHeartbeats 650000 in
theorem all_cross_rows (u t ti x xi : Rat) (ht : t*ti=1) (hx : x*xi=1) :
  op u t ti x xi (cross t x)=crossOut (pol u t ti x xi) := by
  simp only [op,cross,crossOut,pol]
  congr 1 <;> grind
theorem two_independent_observables (a b : Rat) :
 ((a-(-a))/2,(2*b-a-(-a))/2)=(a,b) := by
  congr 1 <;> grind
#print axioms all_plus_rows
#print axioms all_cross_rows
end LQG.Continuum.ReggeTwoPolarizations
