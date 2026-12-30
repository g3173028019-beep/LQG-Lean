import Init.Grind
/-! The two compact-link sources and their induced curls in the actual cubic
incidence complex; exact contraction through the pinned boost star. -/
namespace LQG.Continuum.HanInducedCompactSusceptibility
abbrev Site := Int × Int × Int × Int
def origin : Site := (0,0,0,0)
def step (x : Site) (i : Nat) (s : Int) : Site :=
  match i with
  | 0 => (x.1+s,x.2.1,x.2.2.1,x.2.2.2)
  | 1 => (x.1,x.2.1+s,x.2.2.1,x.2.2.2)
  | 2 => (x.1,x.2.1,x.2.2.1+s,x.2.2.2)
  | _ => (x.1,x.2.1,x.2.2.1,x.2.2.2+s)
structure Face where
  x : Site
  i : Nat
  j : Nat
  b : Int
structure Corner where
  x : Site
  a : Nat
  b : Nat
  w : Int
/-- Exact positive-oriented plaquette curl of a unit source on (x,i). -/
def source (x : Site) (i : Nat) : List Face :=
  ([0,1,2,3] : List Nat).flatMap fun j =>
    if i == j then [] else
      let s : Int := if i < j then 1 else -1
      [⟨x,min i j,max i j,s⟩, ⟨step x j (-1),min i j,max i j,-s⟩]
def corners (p : Face) : List Corner :=
  let x := p.x
  let i := p.i
  let j := p.j
  [⟨x,2*j,2*i,p.b⟩,⟨step x i 1,2*i+1,2*j,p.b⟩,
   ⟨step (step x i 1) j 1,2*j+1,2*i+1,p.b⟩,⟨step x j 1,2*i,2*j+1,p.b⟩]
def A := source origin 0
def B := source (step origin 1 1) 2
def disjoint (as bs : List Face) : Bool :=
  as.all fun p => bs.all fun q => !(p.x == q.x && p.i == q.i && p.j == q.j)
theorem no_shared_face : disjoint A B = true := by decide +kernel
/-- 48 times pinned inverse physical star Laplacian, with the pinned
slot itself extended by zero. Slots 2i,2i+1 are opposite. -/
def h (pin a b : Nat) : Int :=
  let other := if pin % 2 == 0 then pin+1 else pin-1
  if a == pin || b == pin then 0 else
  if a == b then (if a == other then 16 else 14) else
  if a == other || b == other then 8 else
  if a / 2 == b / 2 then 6 else 7
def pair (pin : Nat) (p q : Corner) : Int :=
  if p.x == q.x then
    2*p.w*q.w*(h pin p.a q.a*h pin p.b q.b-h pin p.a q.b*h pin p.b q.a)
  else 0
def traceNumer (pin : Nat) : Int :=
  ((A.flatMap corners).map fun p => ((B.flatMap corners).map (pair pin p)).sum).sum
set_option maxRecDepth 4096 in
theorem actual_two_link_minor : traceNumer 0 = 96 := by decide +kernel
theorem deflection : -(96:Rat)/(16*48^2) = -1/384 := by decide +kernel
theorem wick_prefactor (k c : Rat) (hkc : k*c=1) :
    k^2*c^2=1 := by
  calc k^2*c^2 = (k*c)*(k*c) := by grind
       _ = 1 := by rw [hkc]; decide +kernel
#print axioms no_shared_face
#print axioms actual_two_link_minor
#print axioms deflection
end LQG.Continuum.HanInducedCompactSusceptibility
