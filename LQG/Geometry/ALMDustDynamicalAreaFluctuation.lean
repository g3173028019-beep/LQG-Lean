import Lean

/-!
The genuine spin-two Hamiltonian loop has a five-point endpoint spectrum.
This compressed calculation retains the entire magnetic marginal, including the
part perpendicular to the Hamiltonian mode. It computes *single-generator*
matrix elements. It is not a truncation of the real-time unitary.
-/
namespace LQG.Geometry.ALMDustDynamicalAreaFluctuation
open Lean.Grind

structure Marks where
  neg2 : Rat
  neg1 : Rat
  zero : Rat
  pos1 : Rat
  pos2 : Rat
deriving Inhabited

def constM (s : Rat) : Marks := ⟨s,s,s,s,s⟩
def mark (u : Marks) : Marks := ⟨-2*u.neg2,-u.neg1,0,u.pos1,2*u.pos2⟩
def lin (x : Rat) (u : Marks) (y : Rat) (v : Marks) : Marks :=
  ⟨x*u.neg2+y*v.neg2,x*u.neg1+y*v.neg1,x*u.zero+y*v.zero,
   x*u.pos1+y*v.pos1,x*u.pos2+y*v.pos2⟩
def ip (u v : Marks) : Rat :=
  (2*u.neg2*v.neg2+5*u.neg1*v.neg1+6*u.zero*v.zero+
   5*u.pos1*v.pos1+2*u.pos2*v.pos2)/20

theorem sourceMarginal :
    ip (constM 1) (constM 1)=1 ∧ ip (mark (constM 1)) (constM 1)=0 ∧
    ip (mark (constM 1)) (mark (constM 1))=13/10 := by decide +kernel

structure Strip where
  bare : Rat
  one : Marks

def pair (u v : Strip) : Rat := u.bare*v.bare+ip u.one v.one
def sub (u v : Strip) : Strip := ⟨u.bare-v.bare,lin 1 u.one (-1) v.one⟩
def area (u : Strip) : Strip := ⟨0,mark u.one⟩
def gen (ell d : Rat) (u : Strip) : Strip :=
  ⟨ell*u.bare+d*ip (constM 1) u.one,lin (d*u.bare) (constM 1) ell u.one⟩
def realBracket (ell d : Rat) (u : Strip) : Strip :=
  sub (gen ell d (area u)) (area (gen ell d u))
def seed (z : Rat) : Strip := ⟨1,constM z⟩

theorem centeredPair (ell d z : Rat) :
    pair (seed z) (area (seed z))=0 ∧
    pair (seed z) (realBracket ell d (seed z))=0 := by
  simp only [pair,seed,area,realBracket,sub,gen,ip,lin,mark,constM]
  constructor <;> grind

theorem twoTimeJet (ell d z : Rat) :
    pair (seed z) (seed z)=1+z^2 ∧
    pair (area (seed z)) (area (seed z))=(13/10)*z^2 ∧
    pair (area (seed z)) (realBracket ell d (seed z))=-(13/10)*z*d := by
  simp only [pair,seed,area,realBracket,sub,gen,ip,lin,mark,constM]
  constructor
  · grind
  constructor <;> grind

/-- Denominator-cleared commutator and one-frequency field-width calibration.
The initial momentum variance is NOT specified by these two identities. -/
theorem portCalibration (s d z w : Rat) (hw : z*w = -d) :
    2*w*(z^2*s) = -2*z*d*s ∧
    -(z*d*s) - z*d*s = -2*z*d*s := by
  constructor <;> grind

/-- An explicit window on which a measured initial commutator slope cannot
change sign if the second-derivative remainder has the indicated bound. -/
theorem retainedResponse (x target err : Rat) (hpos : 0<target)
    (h : x=target+err) (hrem : 2*err≥ -target) : 0<x := by grind

/-- The finite ordered product carries the ordered two-point covariance;
reversing it flips its imaginary part. This is the Gaussian phase rule,
rather than a simultaneous classical probability law. -/
structure C2 where
  xx : Rat
  yy : Rat
  xyRe : Rat
  xyIm : Rat
def orderedReal (c : C2) (s t : Rat) :=
  -(s^2*c.xx+t^2*c.yy)/2-s*t*c.xyRe
def orderedImag (c : C2) (s t : Rat) := -s*t*c.xyIm
def opposite (c : C2) : C2 := ⟨c.yy,c.xx,c.xyRe,-c.xyIm⟩

theorem swapped (c : C2) (s t : Rat) :
    orderedReal (opposite c) t s=orderedReal c s t ∧
    orderedImag (opposite c) t s= -orderedImag c s t := by
  simp only [orderedReal,orderedImag,opposite]
  constructor <;> grind

end LQG.Geometry.ALMDustDynamicalAreaFluctuation
