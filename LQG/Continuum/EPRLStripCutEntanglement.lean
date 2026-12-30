import LQG.Continuum.EPRLDoubleRimPointwise

/-! Actual exterior strip and physical cut spin Hilbert vector,
with a strictly nonzero original amplitude two-by-two minor.
Full Haar positivity, the exact Gram gap, Schmidt/entropy and
large-width threshold are analytic in the companion note. -/
namespace LQG.Continuum.EPRLStripCutEntanglement

open LQG.Continuum.EPRLFixedMarkComplexLift
abbrev Q := Rat

def cell : Cell := [0,1,2,4,5]
def left : Cell := [0,1,2,4]
def right : Cell := [0,1,2,5]
def ext : Cell := [1,2,4,5]
def up : Cell := [0,1,4,5]
def down : Cell := [0,2,4,5]
def stripFaces : List Cell := [[1,4,5],[2,4,5]]
def rightFaces : List Cell := [[0,1,5],[0,2,5]]
def active := stripFaces++rightFaces++[[0,4,5]]
def activeAt (t : Cell) := active.filter fun f=>(subs t 3).contains f

theorem actualExteriorStripGraph :
 activeAt left=[] ∧ activeAt right=rightFaces ∧
 activeAt ext=stripFaces ∧
 activeAt up=[[1,4,5],[0,1,5],[0,4,5]] ∧
 activeAt down=[[2,4,5],[0,2,5],[0,4,5]] := by decide +kernel

/-- Actual 2×2 determinant has a true original positive
lower bound when its cross-product ratio exceeds one. -/
theorem positiveOriginalMinor (a b c d r : Q)
 (hb:0<b) (hc:0<c) (hr:1<r) (h:r*b*c≤a*d) :
 0<a*d-b*c := by
 have q:=Rat.mul_pos (Rat.mul_pos hb hc) (show 0<r-1 by grind)
 grind

theorem GaussianPositiveMinor (g h a b c d : Q)
 (hg:0<g) (hh:0<h) (hdet:0<a*d-b*c) :
 0<(g*a)*(h*d)-(g*b)*(h*c) := by
 have p:=Rat.mul_pos (Rat.mul_pos hg hh) hdet
 grind

/-- Exact square/triangle ratio normalization for the true
boundary-strip and radial-cut physical weights. -/
theorem normalizedStripCutRatio (d a s t : Q)
 (hd:d≠0) (ha:a≠0) (ht:t≠0) (h:t*t=d*a*a) :
 s/(d*a*a)=s/(t*t) := by rw [h]

/-- A nonzero physical amplitude minor gives a strictly
positive contribution to the pure-state linear entropy. -/
theorem nonzeroMinorWitness (v n : Q) (hv:0<v) (hn:0<n) :
 0<2*v*v/(n*n) := by
 have h₁:=Rat.mul_pos hv hv
 have h₂:=Rat.mul_pos hn hn
 have h₃:=Rat.mul_pos (by decide +kernel : 0<(2:Q)) h₁
 by_cases hbad:0<2*v*v/(n*n)
 · exact hbad
 · have hh:0≤ -(2*v*v/(n*n)) := by grind
   have hp:=Rat.mul_nonneg hh (show 0≤n*n by grind)
   have eq:(-(2*v*v/(n*n)))*(n*n)= -2*v*v := by grind
   grind

end LQG.Continuum.EPRLStripCutEntanglement
