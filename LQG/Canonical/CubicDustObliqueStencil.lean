import Std
namespace LQG.Canonical.CubicDustObliqueStencil
abbrev V := Fin 3 → Int
abbrev M := Fin 3 → Fin 3 → Int
def vec (x y z : Int) : V := fun i => if i=0 then x else if i=1 then y else z
def rows (x y z : V) : M := fun i => if i=0 then x else if i=1 then y else z
def diag (v : V) : M := fun i j => if i=j then v i else 0
def scale (r : Int) (a : M) : M := fun i j => r*a i j
def add (a b : M) : M := fun i j => a i j+b i j
def sub (a b : M) : M := fun i j => a i j-b i j
def prod (a b : M) : M := fun i j =>
  a i 0*b 0 j + a i 1*b 1 j + a i 2*b 2 j
def ld (a : M) : M := fun i j =>
  (if i=j then a 0 0+a 1 1+a 2 2 else 0)-2*a j i
def cross (d : V) : M :=
  rows (vec 0 (-d 2) (d 1)) (vec (d 2) 0 (-d 0)) (vec (-d 1) (d 0) 0)
def terms (a : M) : List Int :=
  [a 0 0,a 0 1,a 0 2,a 1 0,a 1 1,a 1 2,a 2 0,a 2 1,a 2 2]
def q (a : M) : Int :=
  a 0 0*a 1 1-a 0 1*a 1 0+a 1 1*a 2 2-a 1 2*a 2 1+a 2 2*a 0 0-a 2 0*a 0 2
def polar (a b : M) : Int := q (add a b)-q a-q b
def transfer (t d : V) (x : M) : M :=
  let T := diag t
  let D := cross d
  prod T (ld (prod (add (prod T D) (prod D T)) (ld x)))
/-- 8192 times Y for the real vector pulse. t=4 cos²(q_i/2),
d=sin(q_i)/(sqrt(3)/2). These are the two endpoint means,
linear adjugate, actual signed curl, second adjugate and endpoint mean. -/
def pulse (first : Bool) (v : V) : M :=
  let t := if first then vec 3 1 4 else vec 1 1 4
  let d := if first then vec 1 1 0 else vec 1 (-1) 0
  let dot := v 0*d 0+v 1*d 1+v 2*d 2
  let x := prod (diag t) (sub (diag (vec dot dot dot)) (fun i j => v i*d j))
  scale (-3) (transfer t d x)
def gterms (b : Bool) : List Int :=
  let x:=pulse b (vec 1 0 0)
  let y:=pulse b (vec 0 1 0)
  let z:=pulse b (vec 0 0 1)
  [polar x x, polar x y, polar x z, polar y y, polar y z, polar z z]
theorem actual_pulse :
    terms (pulse true (vec 1 (-1) 0))=[0,0,36,0,0,-36,-336,240,0] := by decide +kernel
theorem actual_first :
    gterms true=[-155520,-134784,0,-72576,0,-59904] := by decide +kernel
theorem actual_second :
    gterms false=[-129600,129600,0,-129600,0,0] := by decide +kernel
/-- 256 times dY for the exactly untilted pure z-flux sine, with the
same clover transfer but a different (not a vector charge) source. -/
def pureZ : M := scale (-1) (transfer (vec 3 1 4) (vec 1 1 0) (diag (vec 0 0 1)))
theorem z_response :
    [polar (pulse true (vec 1 0 0)) pureZ,
     polar (pulse true (vec 0 1 0)) pureZ,
     polar (pulse true (vec 0 0 1)) pureZ]=[-33408,-20352,0] := by decide +kernel
end LQG.Canonical.CubicDustObliqueStencil