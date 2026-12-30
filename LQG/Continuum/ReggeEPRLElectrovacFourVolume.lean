import Init.Grind
/-! Exact finite ingredients of a four-macroscopic-dimensional Regge-
Maxwell/AdS2xT2 convergence example. The recurrence and uniform finite
time bound are derived analytically in continuum-regge-eprl-full-electrovac.md.
No quantum amplitude is asserted. -/
namespace LQG.Continuum.ReggeEPRLElectrovacFourVolume
def pairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def orders : List (List Nat) := [
[0,1,2,3],
[0,1,3,2],
[0,2,1,3],
[0,2,3,1],
[0,3,1,2],
[0,3,2,1],
[1,0,2,3],
[1,0,3,2],
[1,2,0,3],
[1,2,3,0],
[1,3,0,2],
[1,3,2,0],
[2,0,1,3],
[2,0,3,1],
[2,1,0,3],
[2,1,3,0],
[2,3,0,1],
[2,3,1,0],
[3,0,1,2],
[3,0,2,1],
[3,1,0,2],
[3,1,2,0],
[3,2,0,1],
[3,2,1,0]]
def bit (x : Bool) : Int := if x then 1 else 0
/-- Twice the differential of the pulled-back simplex Gram G in actual,
independently varied squared edge (a,b); barycentric frame based at v0. -/
def dg (a b i j : Nat) : Int :=
   bit (a==0 && b==i+1)+bit (a==0 && b==j+1)-
   bit (a==min (i+1) (j+1) && b==max (i+1) (j+1))
def inc (at0 k : Nat) : Int := bit (k+1==at0+1)-bit (k+1==at0)
def pull (a b at0 : Nat) : Int :=
   ((List.range 4).map fun i =>
      ((List.range 4).map fun j=>inc at0 i*dg a b i j*inc at0 j).sum).sum
def allEdge (u : List Nat) : Bool := [2,3].all fun ax =>
  let k:=u.idxOf ax
  pairs.all fun e=>pull e.1 e.2 k==2*bit (e.1==k && e.2==k+1)
theorem all_genuine_primal_row_channels : orders.length=24 ∧ orders.all allEdge=true := by decide +kernel
def tri (u : List Nat) : Bool := decide (u.idxOf 0 < u.idxOf 1)
def basepos (u : List Nat) (ax : Nat) :=
   (u.take (u.idxOf ax)).countP (fun j=>j==0 || j==1)
def num (b : Bool) (at0 ax : Nat) : Nat :=
  (orders.filter fun u=> tri u==b && basepos u ax==at0).length
theorem each_triangle_gives_one_third :
  [true,false].all (fun b=>[2,3].all (fun ax=>[0,1,2].all (fun i=>num b i ax==4)))=true := by decide +kernel
def one (i j : Nat) : Rat := if i==j then 1 else 0
def shape (i j : Nat) : Rat :=
  let k0:=one i 0-one j 0
  let k1:=one i 1-one j 1
  let k2:=one i 2-one j 2
  let k3:=one i 3-one j 3
  (-4)*(k0+3*k1+5*k2+7*k3)^2+(9/8*k1)^2+(9/16*k2)^2+(9/16*k3)^2
theorem uniform_spacelike_face_margin :
  [0,1,2,3].all (fun i=>[0,1,2,3,4].all (fun j=> i==j || decide (shape i j ≤ -4)))=true :=
  by decide +kernel
def stepTail (q : Rat) : Rat := (-q)^9/(9*(1-q^2))
def logPoly (q : Rat) : Rat := q+q^3/3+q^5/5+q^7/7
def areaInit (q : Rat) : Rat :=
  let s:=2*q/(1-q^2); let c:=(1+q^2)/(1-q^2)
  let l:Rat:=1/9; let tau:Rat:=1/32; let l1:=l+2*tau*s
  let b:=l*l1*c*(12*s+16*s^3)/4
  2*(2*(l*tau*c/2+b)+(l1*tau*c/2-b))/3
def lo : Rat := -11855392783/27487790694400
def hi : Rat := -5927696391/13743895347200
theorem true_finite_time_root_bracket :
  lo<hi ∧ hi<0 ∧ 8*(logPoly lo+stepTail lo)+areaInit lo<0 ∧
  0<8*(logPoly hi-stepTail hi)+areaInit hi := by decide +kernel
/- Uniform explicit error bookkeeping for kappa=1, tau<=1/400,
hx=(32/9)tau, |a|,|p|<=2, |p_next-p|<=4tau. -/
theorem conservative_remainder_margins :
    (2*81/10:Rat)+7/10+(4/3)*(4*(61/10)*4+2*2*(201/100)*(25/2)) < 310 ∧
    (531/100:Rat)<6 ∧ (333/100:Rat)*(160+156/400)<550 := by decide +kernel
/-- Product of the six genuine spacelike-facet tangent transports in the independent rational fixture. -/
theorem measured_boost_lorentz :
  let c:Rat:=47567943126660881/47566802521884800
  let s:Rat:=329410299259119/47566802521884800
  1<c ∧ 0<s ∧ c*c-s*s=1 := by decide +kernel
#print axioms true_finite_time_root_bracket
#print axioms all_genuine_primal_row_channels
end LQG.Continuum.ReggeEPRLElectrovacFourVolume
