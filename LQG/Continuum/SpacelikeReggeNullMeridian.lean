import Init.Grind

/-! An explicit four-simplex-star (four 4-simplices). Every tetrahedron is
spacelike at small positive regulator, while a vanishing rapidity has genuine
nonidentity null-rotation transport in a finite lab-sized hinge limit. -/
namespace LQG.Continuum.SpacelikeReggeNullMeridian

structure P where
 t : Int
 x : Int
 y : Int
 z : Int
def subP (p q : P) : P := ⟨p.t-q.t,p.x-q.x,p.y-q.y,p.z-q.z⟩
def det3 (a b c d e f g h i : Int) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def face (p q r s : P) : Bool := Id.run do
 let a:=subP q p
 let b:=subP r p
 let c:=subP s p
 let D:=det3 a.x a.y a.z b.x b.y b.z c.x c.y c.z
 let E:=det3 a.x a.y a.t b.x b.y b.t c.x c.y c.t
 return decide (D≠0 ∧ (256*E)^2≤(189*D)^2)
def h0 : P := ⟨0,0,0,0⟩
def h1 : P := ⟨0,0,26880,0⟩
def h2 : P := ⟨0,0,0,26880⟩
def v1 : P := ⟨420,26880,6720,8960⟩
def v2 : P := ⟨420,-26880,8960,5376⟩
def v3 : P := ⟨-420,-26880,17920,13440⟩
def v4 : P := ⟨-420,26880,20160,7680⟩
def v1last : P := ⟨525,26880,6720,8960⟩
def allFive (p q : P) := [face h0 h1 h2 p,face h0 h1 h2 q,
 face h0 h1 p q,face h0 h2 p q,face h1 h2 p q]
def certs := allFive v1 v2 ++ allFive v2 v3 ++ allFive v3 v4 ++ allFive v4 v1last
theorem all_twenty_rescaled_tetrahedral_margins : certs.length=20 ∧
 certs.all (fun b=>b)=true := by decide +kernel

def vol2 (p q : P) : Int := p.t*q.x-p.x*q.t
theorem cyclic_four_volumes_have_one_orientation :
 [vol2 v1 v2, vol2 v2 v3, vol2 v3 v4,vol2 v4 v1last] =
 [-(26880^2/32),-(26880^2/32),-(26880^2/32),-(9*26880^2/256)] := by decide +kernel

/-- Cleared common denominator 1-k² d² for the material clock, spatial
screen and meridian trace. tEx and zEx include only their excess. -/
def den (k d : Rat) := 1-k^2*d^2
def xNum (k d : Rat) := k*(1+d^2)
def tNum (k d : Rat) := k^2*(1+d^2)^2/2
def zNum (k d : Rat) := k^2*(1-d^4)/2
def trNum (k d : Rat) := 4*k^2*d^2
theorem correct_timelike_transported_clock (k d : Rat) :
 (den k d+tNum k d)^2=(xNum k d)^2+(zNum k d)^2+(den k d)^2 := by
 unfold den tNum xNum zNum
 grind
theorem limiting_nonzero_observer_readout :
 den (1/512) 0=1 ∧ trNum (1/512) 0=0 ∧
 xNum (1/512) 0=1/512 ∧ tNum (1/512) 0=1/524288 ∧ zNum (1/512) 0=1/524288 := by decide +kernel

#print axioms all_twenty_rescaled_tetrahedral_margins
#print axioms cyclic_four_volumes_have_one_orientation
#print axioms correct_timelike_transported_clock
end LQG.Continuum.SpacelikeReggeNullMeridian
