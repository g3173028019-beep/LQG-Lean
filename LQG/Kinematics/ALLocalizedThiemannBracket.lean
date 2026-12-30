import LQG.Kinematics.ALBarberoFlatBeltrami

/-! Classical QSD double-bracket identity with nonconstant inner lapse.
The derivative of the spin connection contributes the skew gradient
row. It cancels upon symmetric triad projection, but not when naively
squaring the unsymmetrized local rows. -/
namespace LQG.Kinematics.LocalizedThiemannBracket
open Lean.Grind
open LQG.Kinematics.BarberoFlatBeltrami (S M trS)
variable {R : Type} [CommRing R]

/-- 2 delta(e) for a general densitized-triad variation at e=I.
All off-diagonal indices are transposed. -/
def twiceDeltaCoframe (h:M R) : M R :=
  let t:=h.aa+h.bb+h.cc
  ⟨t-2*h.aa,-2*h.ba,-2*h.ca,-2*h.ab,t-2*h.bb,-2*h.cb,
   -2*h.ac,-2*h.bc,t-2*h.cc⟩

/-- dN wedge e_i wedge delta e^i equals the signed skew row paired
with delta E, not zero for a general compactly supported variation. -/
theorem spin_connection_boundary (h:M R) (x y z:R) :
    let v:=twiceDeltaCoframe h
    x*(v.cb-v.bc)+y*(v.ac-v.ca)+z*(v.ba-v.ab)=
      2*((-z)*h.ab+y*h.ac+z*h.ba-x*h.bc-y*h.ca+x*h.cb) := by
  dsimp [twiceDeltaCoframe]
  grind

/-- x,y,z are the orthonormal components of grad N /(2 gamma). -/
def rows (n x y z:R) (k:S R) : M R :=
  ⟨n*k.a,n*k.d-z,n*k.e+y,n*k.d+z,n*k.b,n*k.f-x,n*k.e-y,n*k.f+x,n*k.c⟩
def lorentz (t:M R) :=
  (t.aa+t.bb+t.cc)^2-(t.aa^2+t.bb^2+t.cc^2+
                        2*(t.ab*t.ba+t.ac*t.ca+t.bc*t.cb))
def kinetic (k:S R) :=
  (trS k)^2-(k.a^2+k.b^2+k.c^2+2*(k.d^2+k.e^2+k.f^2))

theorem symmetry_repairs (n x y z:R) (k:S R) :
    let t:=rows n x y z k
    t.ab+t.ba=2*n*k.d ∧ t.ac+t.ca=2*n*k.e ∧ t.bc+t.cb=2*n*k.f := by
  dsimp [rows]
  refine ⟨?_,?_,?_⟩ <;> grind

theorem scalar_error (n x y z:R) (k:S R) :
    lorentz (rows n x y z k)=n^2*kinetic k+2*(x^2+y^2+z^2) := by
  dsimp [lorentz,rows,kinetic,trS]
  grind

/-- The volume variation of the Euclidean curvature is
gamma[(tr K)I-K], whose trace is twice the genuine mean curvature. -/
theorem torsion_trace (a b c gam : R) :
    gam*(b+c)+gam*(a+c)+gam*(a+b)=2*gam*(a+b+c) := by grind

#print axioms spin_connection_boundary
#print axioms symmetry_repairs
#print axioms scalar_error
end LQG.Kinematics.LocalizedThiemannBracket
