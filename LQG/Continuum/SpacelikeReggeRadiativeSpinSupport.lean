import Init.Grind

/-! Actual spin assignment from Lorentz Heron areas on all four ordinary
simplices of the null-meridian star. Upward integer rounding preserves all
Gauss admissibilities, including when closest-spin rounding would be delicate. -/
namespace LQG.Continuum.SpacelikeReggeRadiativeSpinSupport

structure P where
 t : Int
 x : Int
 y : Int
 z : Int
def subP (p q : P) : P := ⟨p.t-q.t,p.x-q.x,p.y-q.y,p.z-q.z⟩
def md (p q : P) : Int := -p.t*q.t+p.x*q.x+p.y*q.y+p.z*q.z
def gram (a b c : P) :=
 let v:=subP b a
 let w:=subP c a
 md v v*md w w - (md v w)^2
def R : Int := 1921535841010974720
def h0 : P := ⟨0,0,0,0⟩
def h1 : P := ⟨0,0,1921535841010974720,0⟩
def h2 : P := ⟨0,0,0,469124961184320⟩
def v1 : P := ⟨7330077518505,1921535841010974720,480383960252743680,156374987061440⟩
def v2 : P := ⟨7330077518505,-1921535841010974720,640511947003658240,93824992236864⟩
def v3 : P := ⟨-7330077518505,-1921535841010974720,1281023894007316480,234562480592160⟩
def v4 : P := ⟨-7330077518505,1921535841010974720,1441151880758231040,134035703195520⟩
def v1last : P := ⟨9162596898135,1921535841018839040,480383960252743680,156374987061440⟩
def grams (p q : P) := [gram h0 h1 h2,gram h0 h1 p,gram h0 h1 q,gram h0 h2 p,
 gram h0 h2 q,gram h0 p q,gram h1 h2 p,gram h1 h2 q,gram h1 p q,gram h2 p q]
def fits (g j : Int) : Bool := decide (4*R^4*(j-2)^2 < 262144^2*g ∧
 262144^2*g ≤ 4*R^4*(j-1)^2)
def check (p q : P) (js : List Int) := ((grams p q).zipWith fits js).all (fun b => b)
theorem forty_incident_heron_spin_brackets :
 check v1 v2 [33,131074,131074,34,35,76460,131074,131074,185687,76460]=true ∧
 check v2 v3 [33,131074,131074,35,40,43692,131074,131074,43692,43692]=true ∧
 check v3 v4 [33,131074,131074,40,41,185687,131074,131074,76460,185687]=true ∧
 check v4 v1last [33,131074,131074,41,34,65538,131074,131074,65538,65538]=true := by decide +kernel

def idim (h s t u : Int) :=
  max 0 (min (s+h) (t+u)-max (s-h).natAbs (t-u).natAbs + 1 : Int)
theorem exact_four_internal_dimensions :
 (([34,35,40,41] : List Int).map (fun s=>idim 33 s 131074 131074))=[67,67,67,67] := by decide +kernel
theorem rounding_margin (a b c d : Nat) (hle : a≤b+c+d) :
 (a+1)+2≤(b+1)+(c+1)+(d+1) := by omega

#print axioms forty_incident_heron_spin_brackets
#print axioms exact_four_internal_dimensions
end LQG.Continuum.SpacelikeReggeRadiativeSpinSupport
