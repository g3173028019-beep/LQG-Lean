import Std
namespace LQG.Geometry.ClosedVectorReggePartners
abbrev V:=Rat×Rat×Rat
def add (a b:V):V:=(a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def dot (a b:V):Rat:=a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cross (a b:V):V:=(a.2.1*b.2.2-a.2.2*b.2.1,
 a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)
def xy (b:Bool):Rat×Rat:=if b then (7/25,-24/25) else (1,0)
def f1 (b:Bool):V:=let r:=xy b; (3*r.1,3*r.2,4)
def f2 (b:Bool):V:=let r:=xy b; (-3*r.1,-3*r.2,0)
def f0:V:=(9/5,12/5,0)
def f3:V:=(-9/5,-12/5,-4)
def q (b:Bool):Rat:=dot (cross (f1 b) (f2 b)) f0
def W (x y:V):Rat:=dot x x*dot y y-(dot x y)^2
def sq (x:V) (b:Bool):Rat:=3*W x f3/(-q b)
theorem genuine (b:Bool):add (add (f1 b) (f2 b)) (add f0 f3)=(0,0,0) ∧
 q b=(-144/5) ∧ (dot (f1 b) (f1 b),dot (f2 b) (f2 b),dot f0 f0,dot f3 f3)=(25,9,9,25) := by
 cases b <;> decide +kernel
theorem true_face_metric :
 (sq (f1 false) false,sq (f2 false) false,sq f0 false)=(87/5,102/5,15) ∧
 (sq (f1 true) true,sq (f2 true) true,sq f0 true)=(267/5,102/5,15) := by decide +kernel
def relativeResponse (b:Bool):Rat:=(cross (f1 b) (f2 b)).2.1/(2*q b)
theorem source_test : relativeResponse false=5/24 ∧ relativeResponse true=7/120 ∧
 relativeResponse false-relativeResponse true=3/20 := by decide +kernel
#print axioms true_face_metric
#print axioms source_test
end LQG.Geometry.ClosedVectorReggePartners
