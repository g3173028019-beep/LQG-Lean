import Std
namespace LQG.Geometry.BareVectorBackground
open Lean.Grind
structure P where
 x:Int
 y:Int
 z:Int
 deriving DecidableEq
def add (u v:P):P:=⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def neg (u:P):P:=⟨-u.x,-u.y,-u.z⟩
def ip (u v:P):Int:=8*u.x*v.x-4*(u.x*v.y+u.y*v.x)+8*u.y*v.y+u.z*v.z
def h (i:Fin 3):P:=if i=0 then ⟨1,0,1⟩ else if i=1 then ⟨0,1,1⟩ else ⟨-1,-1,1⟩
def b (i:Fin 3):P:=⟨-(h i).x,-(h i).y,1⟩
def rot (u:P):P:=⟨-u.y,u.x-u.y,u.z⟩
def turn (u:P):P:=⟨-2*u.x+u.y+u.z,u.x-2*u.y+u.z,4*u.x+4*u.y+u.z⟩
theorem real_cells : ∀i:Fin 3,add (add (b (i+1)) (neg (b i))) (add (h (i+1)) (neg (h i)))=⟨0,0,0⟩ ∧ ip (h i) (h i)=9 ∧ ip (b (i+1)) (neg (b i))=3 ∧ ip (b (i+1)) (h (i+1))= -7 ∧ ip (b (i+1)) (neg (h i))= -5:=by decide +kernel
theorem genuine_turn (x y:P):ip (turn x) (turn y)=9*ip x y:=by simp only [turn,ip];grind
theorem branches : turn (b 0)=⟨3,0,-3⟩ ∧ turn (b 1)=⟨0,3,-3⟩ ∧ turn ⟨1,1,4⟩=⟨3,3,12⟩ ∧ turn (h 0)=⟨-1,2,5⟩ ∧ rot (rot (turn (rot (h 0))))=⟨-3,-2,5⟩ ∧ add (h 0) (add (h 1) (h 2))=⟨0,0,3⟩:=by decide +kernel
theorem angle : ip ⟨-1,2,0⟩ ⟨-3,-2,0⟩=8 ∧ ip ⟨-1,2,0⟩ ⟨-1,2,0⟩=56 ∧ ip ⟨-3,-2,0⟩ ⟨-3,-2,0⟩=56:=by decide +kernel
def stretch (x:Rat):=(3-7*x)/(1+3*x)
def angle2 (x:Rat):=((1-x)^2-48*x^2)/((1-x)^2+48*x^2)
theorem second_area : stretch (1/9)=5/3 ∧ angle2 (1/9)=1/7 ∧ stretch (1/13)=2 ∧ angle2 (1/13)=1/2:=by decide +kernel
#print axioms real_cells
#print axioms genuine_turn
end LQG.Geometry.BareVectorBackground
