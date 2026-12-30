import LQG.Geometry.OrientedShapeCommutator
/-! Casimir selection for a vector observable on any cut. Work with
magnetic moments X_a(w)=<left|T_a J_w|right>. Source angular momenta
need not commute: their actual cyclic Lie bracket produces the missing
longitudinal piece in the degree-three annihilator. This is the
spin-one reduction derived, not a Wigner-Eckart assumption. -/
namespace LQG.Geometry.CutVectorSelection
open Lean.Grind LQG.Geometry.PhysicalPauliPermutations
variable {R:Type} [CommRing R]

abbrev Wd:=List Axis
abbrev XData (R:Type):=Axis→Wd→R
def cyc:Axis→Axis | .x=>.y | .y=>.z | .z=>.x
def prev (a:Axis):=cyc (cyc a)
def curl (i:R) (X:XData R) (a:Axis) (w:Wd):=
 i*(X (cyc a) (prev a::w)-X (prev a) (cyc a::w))
def contraction (X:XData R) (w:Wd):=X .x (.x::w)+X .y (.y::w)+X .z (.z::w)
def longitudinal (X:XData R) (a:Axis) (w:Wd):=contraction X (a::w)
def commutes (i:R) (f:Wd→R):=∀(pre:Wd)(a:Axis)(w:Wd),
 f (pre++a::cyc a::w)-f (pre++cyc a::a::w)=i*f (pre++prev a::w)
def sourceCas (c:R) (f:Wd→R):=∀w,
 f (.x::.x::w)+f (.y::.y::w)+f (.z::.z::w)=c*f w

theorem contract_bracket (i:R) (X:XData R) (hc:∀a,commutes i (X a)):
 commutes i (contraction X) := by
 intro p a w
 have x:=hc .x (.x::p) a w;have y:=hc .y (.y::p) a w;have z:=hc .z (.z::p) a w
 simp only [List.cons_append,contraction] at *;grind

theorem curl_long (i:R) (ii:i*i= -1) (X:XData R) (hc:∀a,commutes i (X a)) (a:Axis) (w:Wd):
 curl i (longitudinal X) a w= -(longitudinal X a w) := by
 have m:=contract_bracket i X hc [] (cyc a) w
 cases a <;> simp only [curl,longitudinal,cyc,prev,List.nil_append] at * <;> grind

theorem curl_square (i:R) (ii:i*i= -1) (X:XData R) (c:R)
    (hb:∀a,commutes i (X a)) (hs:∀a,sourceCas c (X a)) (a:Axis) (w:Wd):
 curl i (curl i X) a w+curl i X a w=c*X a w-longitudinal X a w := by
 have t:=hs a w
 have p:=hb (cyc a) [] a w
 have q:=hb (prev a) [] (prev a) w
 cases a <;> simp only [curl,cyc,prev,contraction,longitudinal,List.nil_append] at * <;> grind

theorem curl_rel (i:R) (X Y:XData R) (c d:R) (h:∀a w,c*X a w=d*Y a w) (a:Axis) (w:Wd):
 c*curl i X a w=d*curl i Y a w := by
 have u:=h (cyc a) (prev a::w);have v:=h (prev a) (cyc a::w)
 unfold curl;grind

/-- E is the Casimir difference d−2, where d=c_left−c_right.
If T is a vector then 2i(T cross J)=E T in the source-to-target
matrix coefficients. The resulting allowed shifts are not imposed. -/
theorem selection (i:R) (ii:i*i= -1) (X:XData R) (c d:R)
    (hb:∀a,commutes i (X a)) (hs:∀a,sourceCas c (X a))
    (he:∀a w,2*curl i X a w=(d-2)*X a w) (a:Axis) (w:Wd):
 d*(d^2-2*d-4*c)*X a w=0 := by
 have l (a:Axis) (w:Wd):4*longitudinal X a w=(4*c-d*(d-2))*X a w := by
  have s:=curl_square i ii X c hb hs a w
  have t:=curl_rel i (curl i X) X 2 (d-2) he a w
  have e:=he a w;grind
 have h:=curl_rel i (longitudinal X) X 4 (4*c-d*(d-2)) l a w
 rw [curl_long i ii X hb] at h
 have z:=l a w;have e:=he a w;grind

theorem casimir_factor (p q:R):
 let c:=q*(q+1);let d:=p*(p+1)-c
 d*(d^2-2*d-4*c)=(p-q)*(p+q+1)*(p-q-1)*(p+q+2)*(p-q+1)*(p+q) := by dsimp;grind

theorem forbidden (i:R) (ii:i*i= -1) (X:XData R) (p q:R)
 (hb:∀a,commutes i (X a)) (hs:∀a,sourceCas (q*(q+1)) (X a))
 (he:∀a w,2*curl i X a w=(p*(p+1)-q*(q+1)-2)*X a w)
 (cancel:∀v:R,(p-q)*(p+q+1)*(p-q-1)*(p+q+2)*(p-q+1)*(p+q)*v=0→v=0)
 (a:Axis) (w:Wd):X a w=0 := by
 have h:=selection i ii X (q*(q+1)) (p*(p+1)-q*(q+1)) hb hs he a w
 apply cancel
 have z:=casimir_factor p q
 dsimp only at z;rw [←z];exact h

#print axioms curl_square
#print axioms selection
#print axioms forbidden
end LQG.Geometry.CutVectorSelection
