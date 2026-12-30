import LQG.Continuum.PachnerCubeIntegerCertificate
/-! Check all subfaces of the 64 flat Regge circuits: their signed Gram
determinants are nonzero and the same signs as in the base geometry.
All six simplices remain Lorentzian; the edge joining 0 and 1 meets the
opposite tetrahedron in its relative interior (explicit positive
barycentric witnesses). Actual inner products use signature (-+++). -/
namespace LQG.Continuum.ReggeCube
def triGram (k a b c:Nat):Int:=
 let u:=edge k b a;let v:=edge k c a
 inner u u*inner v v-inner u v*inner v u
def tetGram (k a b c d:Nat):Int:=
 let u:=edge k b a;let v:=edge k c a;let w:=edge k d a
 det3 (inner u u) (inner u v) (inner u w)
      (inner v u) (inner v v) (inner v w)
      (inner w u) (inner w v) (inner w w)
def sameType (u v:Int):Bool:=decide (0<u*v)

def chamber (k:Fin 64):Bool:=
 (List.range 6).all fun a=>(List.range a).all fun b=>
 sameType (ell 0 a b) (ell k.val a b) &&
 ((List.range b).all fun c=> sameType (triGram 0 a b c) (triGram k.val a b c) &&
   ((List.range c).all fun d=>sameType (tetGram 0 a b c d) (tetGram k.val a b c d)))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem fixed_causal_type (k:Fin 64):chamber k=true:=by revert k;decide +kernel

def add (v w:Vec):Vec:=⟨v.t+w.t,v.x+w.x,v.y+w.y,v.z+w.z⟩
def origin:Vec:=⟨0,0,0,0⟩
def weight (k v:Nat):Int:=if radius k v=1 then 2 else 1
def weighted (k i:Nat):Vec:=scale (weight k i) (vertex k i)
theorem strict_weights (k:Fin 64)(i:Fin 6):0<weight k.val i.val:=by
  dsimp [weight];split <;>decide
theorem common_interior (k:Fin 64):
 add (weighted k.val 0) (weighted k.val 1)=origin ∧
 add (add (weighted k.val 2) (weighted k.val 3)) (add (weighted k.val 4) (weighted k.val 5))=origin:=by
  revert k;decide +kernel
#print axioms fixed_causal_type
#print axioms common_interior
end LQG.Continuum.ReggeCube
