import Std

/-! Smooth-smearing hypersurface-deformation identities for the true
HLL constraints on regular evolving Gauss preparations. The exact
finite Euler summation-by-parts and ADM trace contraction below are
the algebraic ingredients of the continuum bracket comparison.
This file does not assert exact discrete constraint closure. -/
namespace LQG.Canonical.CubicDustResolvedConstraintAlgebra

structure Sym where
  xx : Rat
  yy : Rat
  zz : Rat
  xy : Rat
  xz : Rat
  yz : Rat

def tr (a : Sym) := a.xx+a.yy+a.zz
def dot (a b : Sym) :=
    a.xx*b.xx+a.yy*b.yy+a.zz*b.zz+2*(a.xy*b.xy+a.xz*b.xz+a.yz*b.yz)
def traceCorrect (a : Sym) : Sym :=
    ⟨a.xx-tr a/2,a.yy-tr a/2,a.zz-tr a/2,a.xy,a.xz,a.yz⟩
def lapseRicci (b : Sym) : Sym :=
    ⟨tr b-b.xx,tr b-b.yy,tr b-b.zz,-b.xy,-b.xz,-b.yz⟩

/-- In THREE spatial dimensions the exact lapse Hessian contraction
in the ADM scalar bracket eliminates its trace correction. -/
theorem scalarLapseTrace (p h : Sym) :
    dot (traceCorrect p) (lapseRicci h)= -dot p h := by
  cases p;cases h
  simp [traceCorrect,lapseRicci,tr,dot]
  grind

abbrev V3 := Rat×Rat×Rat
def crossTerm (p : Sym) (u v : V3) :=
    p.xx*u.1*v.1+p.yy*u.2.1*v.2.1+p.zz*u.2.2*v.2.2+
    p.xy*(u.1*v.2.1+u.2.1*v.1)+
    p.xz*(u.1*v.2.2+u.2.2*v.1)+
    p.yz*(u.2.1*v.2.2+u.2.2*v.2.1)

theorem symmetricGradient (p : Sym) (u v : V3) :
    crossTerm p u v - crossTerm p v u=0 := by
  simp [crossTerm];grind

/-- Exact forward difference / backward weighted transpose.
No smoothness assumption is involved in the cancellation. -/
abbrev Pair := Rat×Rat
def edgeSBP (a b : Pair) : Rat :=
    a.1*(b.2-a.2)+(b.1-a.1)*b.2
theorem edgeProduct (a b : Pair) :
    edgeSBP a b=b.1*b.2-a.1*a.2 := by
  cases a;cases b;simp [edgeSBP];grind

def walkSum (a : Pair) : List Pair → Rat
  | [] => 0
  | b::bs => edgeSBP a b+walkSum b bs
def endOf (a : Pair) : List Pair → Pair
  | [] => a
  | b::bs => endOf b bs

theorem pathSBP (a : Pair) (bs : List Pair) :
    walkSum a bs=(endOf a bs).1*(endOf a bs).2-a.1*a.2 := by
  induction bs generalizing a with
  | nil => simp [walkSum,endOf];grind
  | cons b bs ih =>
    simp only [walkSum,endOf]
    rw [edgeProduct,ih b]
    grind

theorem closedSBP (a : Pair) (bs : List Pair) (h : endOf a bs=a) :
    walkSum a bs=0 := by
  rw [pathSBP,h]
  grind

/-- Constraint algebra readout error in a finite regular orbit:
the lower margin survives both the graph Euler-variation error
and the independent true positive-root pulse calibration. -/
theorem nonzeroBracket (trueVal discrete measured e1 e2 margin : Rat)
    (h : margin≤trueVal) (a : trueVal-e1≤discrete)
    (b : discrete-e2≤measured) (p : e1+e2≤margin/2) :
    margin/2≤measured := by grind

#print axioms scalarLapseTrace
#print axioms symmetricGradient
#print axioms edgeProduct
#print axioms closedSBP
#print axioms nonzeroBracket
end LQG.Canonical.CubicDustResolvedConstraintAlgebra
