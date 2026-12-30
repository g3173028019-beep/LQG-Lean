import LQG.Canonical.VarNestedCubic
/-! Seven fixed xy-laboratory probes determine the entire cubic
without rotating the state or knowing the regular tetrahedron's axes.
Harmonicity uses unit tangents and zero vector centroid. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Cofactor Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
structure Harm (R:Type) where
  A:R
  B:R
  C:R
  D:R
  E:R
  F:R
  J:R
def polynomial (h:Harm R)(v:V R):R:=
  h.A*v.x^3+h.B*v.y^3+h.C*v.z^3+h.D*v.x^2*v.y+h.E*v.x^2*v.z+h.F*v.x*v.y^2+
  (-3*h.A-h.F)*v.x*v.z^2+(-3*h.C-h.E)*v.y^2*v.z+(-3*h.B-h.D)*v.y*v.z^2+h.J*v.x*v.y*v.z
def harmonic(a:Ray→V R):Harm R:=
  ⟨four (fun j=>(a j).x^3),four (fun j=>(a j).y^3),four (fun j=>(a j).z^3),
   3*four (fun j=>(a j).x^2*(a j).y),3*four (fun j=>(a j).x^2*(a j).z),
   3*four (fun j=>(a j).x*(a j).y^2),6*four (fun j=>(a j).x*(a j).y*(a j).z)⟩
def centered(a:Ray→V R):Prop:=
    four (fun j=>(a j).x)=0 ∧ four (fun j=>(a j).y)=0 ∧ four (fun j=>(a j).z)=0
private theorem trace (a:Ray→V R)(u:∀j,dot (a j) (a j)=1)(f:Ray→R)(zero:four f=0):
    four (fun j=>f j*((a j).x^2+(a j).y^2+(a j).z^2))=0:=by
  have row j:=congrArg (fun x:R=>x*f j) (u j)
  have p:=row .a;have q:=row .b;have r:=row .c;have s:=row .d;unfold dot four at *;grind
theorem true_polynomial(a:Ray→V R)(units:∀j,dot (a j) (a j)=1)(z:centered a)(v:V R):
   moment a v=polynomial (harmonic a) v:=by
  have t:=trace a units (fun j=>(a j).x) z.1
  have u:=trace a units (fun j=>(a j).y) z.2.1
  have w:=trace a units (fun j=>(a j).z) z.2.2
  have x:=congrArg (fun y:R=>3*y*(v.x*v.z^2)) t
  have y:=congrArg (fun x:R=>3*x*(v.y*v.z^2)) u
  have r:=congrArg (fun x:R=>3*x*(v.y^2*v.z)) w
  dsimp only [harmonic,polynomial,moment,four,dot] at *;grind

inductive Probe | x | y | z | plusXY | minusY | plusXZ | diagonal
def direction :Probe→V R
  | .x=>⟨1,0,0⟩ | .y=>⟨0,1,0⟩ | .z=>⟨0,0,1⟩ | .plusXY=>⟨1,1,0⟩
  | .minusY=>⟨1,-1,0⟩ | .plusXZ=>⟨1,0,1⟩ | .diagonal=>⟨1,1,1⟩
theorem seven (h k:Harm R)(p:∀i,polynomial h (direction i)=polynomial k (direction i)):h=k:=by
  have a:=p .x;have b:=p .y;have c:=p .z;have d:=p .plusXY
  have e:=p .minusY;have f:=p .plusXZ;have g:=p .diagonal
  cases h;cases k
  simp only [Harm.mk.injEq]
  dsimp only [direction,polynomial] at a b c d e f g;grind
theorem reconstruct (a b:Ray→V R)(ua:∀j,dot (a j) (a j)=1)(ub:∀j,dot (b j) (b j)=1)
   (za:centered a)(zb:centered b)(obs:∀i,moment a (direction i)=moment b (direction i)):
   ∀v:V R,moment a v=moment b v:=by
   have eq:=seven (harmonic a) (harmonic b) (fun i=>by rw [←true_polynomial a ua za,←true_polynomial b ub zb];exact obs i)
   intro v;rw [true_polynomial a ua za,true_polynomial b ub zb,eq]
#print axioms true_polynomial
#print axioms reconstruct
end LQG.Canonical.VarReadout.Third
