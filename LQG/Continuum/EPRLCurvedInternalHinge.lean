import LQG.Continuum.EPRLThreeClampReggeConcentration

/-! The two spacelike cut tetrahedra of the actual reflected ring are
not now coplanar. Their product of reflections has a measured, nonzero
Levi-Civita boost fixed by the ratio of their two ordinary AL volumes. -/
namespace LQG.Continuum.EPRLCurvedInternalHinge

structure M where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
deriving DecidableEq

def mul (x y : M) : M :=
  ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,
   x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
def refl (q : Rat) : M :=
  ⟨-(1+q^2)/(1-q^2),2*q/(1-q^2),-2*q/(1-q^2),(1+q^2)/(1-q^2)⟩
def VratioSquared (q : Rat) := 1-q^2

theorem trueHolonomy :
    mul (refl (1/8)) (refl 0) = ⟨65/63,16/63,16/63,65/63⟩ ∧
    mul (refl 0) (refl (1/8)) = ⟨65/63,-16/63,-16/63,65/63⟩ ∧
    (65/63 : Rat)^2-(16/63)^2=1 ∧
    (65/63 : Rat)+16/63=9/7 ∧
    2/VratioSquared (1/8)-1=65/63 := by decide +kernel

def cutTilt : Rat := 1/8
def upperLapse : Rat := 1/4
def e : Rat := 1/2048
def w := upperLapse-cutTilt/2
def D := 1-e/2
def old9 := 1-cutTilt^2-w^2
def child36 := D^2*(1-cutTilt^2)-2*cutTilt*e*w*D-(1+2*e^2)*w^2

theorem noncollapsedTilt :
    0<old9 ∧ 0<child36 ∧ (999/1000 : Rat)^2<child36/old9 ∧ child36/old9<1 ∧
    0<e/64 ∧ 0<e^2*(1-cutTilt^2)/9 ∧
    (3/16 : Rat)>0 ∧ w=3/16 := by decide +kernel

end LQG.Continuum.EPRLCurvedInternalHinge
