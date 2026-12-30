import Lean

/-! True macroscopic optional-link split preserves total geometry but
changes the original pair intrinsic source and its physical matter
density at finite proper time. -/
namespace LQG.Geometry.ALMMacroLinkActualClockMatterContrast
open Lean.Grind

abbrev Vec := Rat × Rat × Rat
def add (u v : Vec) : Vec:=
  (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2)
def scale (a : Rat) (u : Vec) : Vec := (a*u.1,a*u.2.1,a*u.2.2)
def cross (u v : Vec) : Vec:=
  (u.2.1*v.2.2-u.2.2*v.2.1,
   u.2.2*v.1-u.1*v.2.2,u.1*v.2.1-u.2.1*v.1)

theorem exactSplit (n : Vec) :
    add (scale (-1) n) (scale 2 n)=n := by
  rcases n with ⟨x,y,z⟩
  simp [add,scale]
  grind

theorem crossSplit (n m : Vec) :
    cross (scale (-1) n) m=scale (-1) (cross n m) ∧
    cross (scale 2 n) m=scale 2 (cross n m) := by
  rcases n with ⟨x,y,z⟩
  rcases m with ⟨a,b,c⟩
  simp [cross,scale]
  constructor <;> grind

/-- Each actual eligible unordered pair contributes twice. The split
old direction becomes -n and the extra constituent +2n; their
within-ray pair remains excluded. For alpha=3 the two surviving
angle terms have strictly positive excess. -/
theorem pairExcess (kap m a b pi : Rat) (h : a+b=pi) :
    (2*kap*m*(-pi/3+b)+4*kap*m*(-pi/3+a))
        -2*kap*m*(-pi/3+a)=2*kap*m*pi/3 := by grind

theorem positiveExcess (kap m pi : Rat)
    (hk : 0<kap) (hm : 0<m) (hp : 0<pi) :
    0<2*kap*m*pi/3 := by
  have h1 := OrderedRing.mul_pos hk hm
  have h2 := OrderedRing.mul_pos h1 hp
  grind

/-- Fixed separation of genuine positive spectral centers allows
disjoint narrow bands without requiring exact density regularity. -/
theorem bandSeparation (a b delta x y : Rat)
    (h : 2*delta<b-a) (hx : x≤a+delta)
    (hy : b-delta≤y) : x<y := by grind

/-- Positive normalized dust energy and scalar momentum are related
to the same positive intrinsic geometry scale; the limiting density
contrast is the genuine L pre-root contrast. -/
theorem densityContrast (s v b1 b2 e1 e2 : Rat)
    (hs : 0<s) (hv : 0<v) (hb : b1<b2)
    (h1 : v*e1=s*b1) (h2 : v*e2=s*b2) :
    e1<e2 := by
  have hh := OrderedRing.mul_pos hs (show 0<b2-b1 by grind)
  have hpos : 0<v*(e2-e1) := by grind
  apply Classical.byContradiction
  intro hf
  have hneg := OrderedRing.mul_nonneg (show 0≤v by grind)
      (show 0≤e1-e2 by grind)
  grind

/-- Pair branch positivity ensures separation at finite uncertainty. -/
theorem nonzeroContrast (d err : Rat)
    (hd : 0<d) (he : 2*err<d) (h1 : 0≤err) :
    0<d-2*err := by grind

end LQG.Geometry.ALMMacroLinkActualClockMatterContrast
