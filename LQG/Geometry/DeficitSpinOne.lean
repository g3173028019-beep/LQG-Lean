import Std
namespace LQG.Geometry.DeficitSpinOne
abbrev M:=Nat→Nat→Int
def row (x y z:Int):Nat→Int | 0=>x | 1=>y | _=>z
def cols:M | 0=>row 2 0 (-2) | 1=>row 0 (-3) 3 | _=>row 0 3 3
def r6:M | 0=>row 2 (-6) 10 | 1=>row (-2) 3 5 | _=>row 2 3 1
def a:M:=fun i j=>if i==j then (i:Int) else 0
def b:M | 0=>row 52 42 (-10) | 1=>row 14 39 25 | _=>row (-2) 15 17
def par (i:Nat):Int:=if i==1 then -1 else 1
def c:M:=fun i j=>par i*par j*b i j
def mm (x y:M):M:=fun i j=>x i 0*y 0 j+x i 1*y 1 j+x i 2*y 2 j
def cm (x y:M):M:=fun i j=>mm x y i j-mm y x i j
def eq3 (x y:M):Bool:=[0,1,2].all (fun i=>[0,1,2].all (fun j=>x i j==y i j))
def swap:Nat→Nat | 0=>1 | 1=>0 | _=>2
theorem crossing:eq3 (mm cols r6) (fun i j=>6*cols (swap i) j)=true ∧ eq3 (mm (mm r6 a) r6) b=true:=by decide +kernel
def sk:Nat→M | 0=>fun i j=>36*cm a b i j | 1=>cm b c | _=>fun i j=>36*cm c a i j
def twoGram:M:=fun i j=>let r:=mm (sk i) (sk j);-(r 0 0+r 1 1+r 2 2)
theorem kernel_gram:eq3 twoGram (fun i j=>2*1296*(if i==j then 1043 else 883))=true:=by decide +kernel
#print axioms crossing
#print axioms kernel_gram
end LQG.Geometry.DeficitSpinOne
