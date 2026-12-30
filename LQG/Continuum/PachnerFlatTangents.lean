import LQG.Continuum.PachnerLorentzGeometry
/-! Flat-embedding tangents for both Lorentzian 4→2 circuits. The row of
source and target is an *actual derivative* of the signed Minkowski length squared.
The 14 columns exhibited below lift any independent boundary-length-square
velocity, computed by rational linear algebra and then verified as integer
identities. Common denominator 64; no Hessian formula is used. -/
namespace LQG.Continuum.Pachner42
open BigOperators Finset Matrix
def src:Fin 15→Fin 6:=![0,0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def dst:Fin 15→Fin 6:=![1,2,3,4,5,2,3,4,5,3,4,5,4,5,5]
def etaSign (c:Fin 4):ℤ:=if c=0 then -1 else 1
def inc (e:Fin 15)(v:Fin 6):ℤ:=(if src e=v then 1 else 0)-(if dst e=v then 1 else 0)
def J (p:Data6)(e:Fin 15)(v:Fin 6)(c:Fin 4):ℤ:=
 2*etaSign c*(p (src e) c-p (dst e) c)*inc e v
/-- Exact quadratic change produced by moving one point in one coordinate;
J is the coefficient of the linear term, including the time sign. -/
theorem displacement (p:Data6)(e:Fin 15)(v:Fin 6)(c:Fin 4)(t:ℤ):
 etaSign c*((p (src e) c-p (dst e) c)+t*inc e v)^2=
 etaSign c*(p (src e) c-p (dst e) c)^2+t*J p e v c+
 t^2*etaSign c*(inc e v)^2:=by unfold J;ring
def vA:Fin 14→Fin 6:=![0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def cA:Fin 14→Fin 4:=![0,1,2,3,0,1,2,3,1,2,3,1,2,2]
def liftA:Matrix (Fin 14) (Fin 14) ℤ:=!![-8,-4,-4,-4,0,0,0,0,0,0,0,0,0,0;
 -8,-4,4,4,0,0,0,0,0,0,0,0,0,0;
 -8,4,-4,4,0,0,0,0,0,0,0,0,0,0;
 -8,4,4,-4,0,0,0,0,0,0,0,0,0,0;
 0,0,0,0,8,-4,-4,-4,0,0,0,0,0,0;
 0,0,0,0,8,-4,4,4,0,0,0,0,0,0;
 0,0,0,0,8,4,-4,4,0,0,0,0,0,0;
 0,0,0,0,8,4,4,-4,0,0,0,0,0,0;
 2,1,1,1,-2,1,1,1,-4,4,4,0,0,0;
 2,1,1,1,-2,1,1,1,4,-4,4,0,0,0;
 2,1,1,1,-2,1,1,1,4,4,-4,0,0,0;
 2,1,-3,-3,-2,1,-3,-3,4,-4,-4,0,-8,0;
 2,1,1,1,-2,1,1,1,-4,4,4,8,8,0;
 2,-3,5,1,-2,-3,5,1,-4,4,4,0,8,8]
def vB:Fin 14→Fin 6:=![0,0,0,0,1,1,1,1,2,2,2,3,3,4]
def cB:Fin 14→Fin 4:=![0,1,2,3,0,1,2,3,0,2,3,0,2,2]
def liftB:Matrix (Fin 14) (Fin 14) ℤ:=!![4,8,-8,-8,0,0,0,0,0,0,0,0,0,0;
 4,8,8,8,0,0,0,0,0,0,0,0,0,0;
 -4,8,-8,8,0,0,0,0,0,0,0,0,0,0;
 -4,8,8,-8,0,0,0,0,0,0,0,0,0,0;
 0,0,0,0,4,-8,-8,-8,0,0,0,0,0,0;
 0,0,0,0,4,-8,8,8,0,0,0,0,0,0;
 0,0,0,0,-4,-8,-8,8,0,0,0,0,0,0;
 0,0,0,0,-4,-8,8,-8,0,0,0,0,0,0;
 -1,-2,2,2,-1,2,2,2,4,8,8,0,0,0;
 -1,-2,2,2,-1,2,2,2,-4,-8,8,0,0,0;
 -1,-2,2,2,-1,2,2,2,-4,8,-8,0,0,0;
 -1,-2,-6,-6,-1,2,-6,-6,-4,-8,-8,0,-16,0;
 -1,-2,2,2,-1,2,2,2,4,8,8,-8,16,0;
 3,-2,10,2,3,2,10,2,4,8,8,0,16,16]

def response (p:Data6)(v:Fin 14→Fin 6)(c:Fin 14→Fin 4)(L:Matrix (Fin 14) (Fin 14) ℤ)
 (b:Fin 14)(e:Fin 15):ℤ:=∑j:Fin 14,J p e (v j) (c j)*L b j
/-- For a unit variation of a cross-boundary edge the solved bulk edge moves
by +1/2; for an opposite-tetrahedron edge by -1/4. No free bulk displacement. -/
def jump (b:Fin 14):ℤ:=if b.val<8 then 32 else -16
def spec (b:Fin 14):Fin 15→ℤ:=Fin.cases (jump b) (fun i=>if i=b then 64 else 0)
theorem all_flat_A :∀(b:Fin 14)(e:Fin 15),response A vA cA liftA b e=spec b e:=by decide +kernel
theorem all_flat_B :∀(b:Fin 14)(e:Fin 15),response B vB cB liftB b e=spec b e:=by decide +kernel
#print axioms all_flat_A
#print axioms all_flat_B
end LQG.Continuum.Pachner42
