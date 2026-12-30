import LQG.Continuum.PachnerCubeIntegerCertificate
/-! A genuine four-diffeomorphism gauge orbit in a family of Lorentzian
flat 5→1 length-Regge moves. The bulk vertex is inside an independent
boundary 4-simplex. Its five edge-length squares have four independent
coordinate shifts, not five Gaussian fluctuation modes. All 5 maximal
Faddeev–Popov minors are computed, for independently variable vertices. -/
namespace LQG.Continuum.ReggeCube.FiveOne
open LQG.Continuum.ReggeCube
def basic:Nat→Vec
 | 1=>⟨6,0,0,0⟩
 | 2=>⟨0,2,0,0⟩
 | 3=>⟨0,0,3,0⟩
 | 4=>⟨0,0,0,4⟩
 | _=>⟨-6,-2,-3,-4⟩
def point (k i:Nat):Vec:=if i=0 then ⟨(k%2:Nat),0,0,0⟩ else
 scale ((16+(k/(2^i))%2:Nat):Int) (basic i)
def vEdge (k i j:Nat):Vec:=sub (point k i) (point k j)
def minor (k i:Nat):Int:=
 let e:=fun j=>vEdge k (skip i j) (skip i 0)
 det4 (e 1) (e 2) (e 3) (e 4)
def lengthSq (k i j:Nat):Int:=inner (vEdge k i j) (vEdge k i j)
def total (k i:Nat):Int:=(minor k i).natAbs
def row (k j:Nat):Vec:=
 let e:=vEdge k 0 (j+1)
 ⟨-2*e.t,2*e.x,2*e.y,2*e.z⟩
def orbitMinor (k j:Nat):Int:=
 det4 (row k (skip j 0)) (row k (skip j 1)) (row k (skip j 2)) (row k (skip j 3))
def delta (k i:Nat)(u:Vec):Int:=2*inner (vEdge k 0 i) u
def plus (v w:Vec):Vec:=⟨v.t+w.t,v.x+w.x,v.y+w.y,v.z+w.z⟩
theorem true_length_change (k i:Nat)(u:Vec)(s:Int):
 inner (plus (vEdge k 0 i) (scale s u)) (plus (vEdge k 0 i) (scale s u))=
 lengthSq k 0 i+s*delta k i u+s^2*inner u u:=by
  simp only [plus,scale,inner,delta,lengthSq];grind

def weightedEdge (k i:Nat):Vec:=scale (total k i) (vEdge k 0 i)
def bary (k:Nat):Vec:=plus (weightedEdge k 1)
 (plus (weightedEdge k 2) (plus (weightedEdge k 3) (plus (weightedEdge k 4) (weightedEdge k 5))))

theorem positive_volumes (k:Fin 64)(i:Fin 6):0<total k.val i.val:=by revert k i;decide +kernel
theorem affine_inside (k:Fin 64):bary k.val=⟨0,0,0,0⟩ ∧
 total k.val 0=total k.val 1+total k.val 2+total k.val 3+total k.val 4+total k.val 5:=by
  revert k;decide +kernel
theorem gauge_null (k:Fin 64)(u:Vec):
 total k.val 1*delta k.val 1 u +total k.val 2*delta k.val 2 u
 +total k.val 3*delta k.val 3 u+total k.val 4*delta k.val 4 u
 +total k.val 5*delta k.val 5 u=0:=by
  have z:=congrArg (fun v=>2*inner v u) (affine_inside k).1
  simp only [bary,plus,weightedEdge,scale,inner,delta] at *
  grind

/-- The exact Jacobian for the four gauge conditions using all incident
edges except j; det(2 η e)=−16 det(e), V=|det(e)|/24. -/
theorem fp_minors (k:Fin 64)(j:Fin 5):
 (orbitMinor k.val j.val).natAbs=16*(minor k.val (j.val+1)).natAbs:=by revert k j;decide +kernel
theorem nonzero_jacobians (k:Fin 64)(j:Fin 5):orbitMinor k.val j.val≠0:=by
 revert k j;decide +kernel
#print axioms true_length_change
#print axioms gauge_null
#print axioms fp_minors
end LQG.Continuum.ReggeCube.FiveOne
