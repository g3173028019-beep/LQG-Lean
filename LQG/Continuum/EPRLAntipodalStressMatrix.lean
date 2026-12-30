import Init.Grind

namespace LQG.Continuum.EPRLAntipodalStressMatrix

/-! Physical stress response and exact transfer to genuine vacuum Weyl amplitudes.
The interval pencil certificate with 444 original EPRL coordinates is separate. -/
def cube : List (Rat×Rat×Rat) :=
 [16388809/10000000,16388810/10000000].flatMap fun a=>
 [-7453625/10000000,-7453624/10000000].flatMap fun b=>
 [19712215/10000000,19712216/10000000].map fun c=>(a,b,c)
def q (m:Rat×Rat×Rat) (x y:Rat×Rat) : Rat :=
 (m.1*x.1*y.1+m.2.1*(x.1*y.2+x.2*y.1)+m.2.2*x.2*y.2)/2
def a : Rat×Rat := (45823/393216,48895/196608)
def b : Rat×Rat := (1/96,0)

theorem waveQuadraticArithmetic :
 cube.all (fun m=>decide
 (50484840956 < 10^12*q m a a ∧ 10^12*q m a a < 50484847627 ∧
  29265093 < 10^12*q m a b ∧ 10^12*q m a b < 29265285 ∧
  88914979 < 10^12*q m b b ∧ 10^12*q m b b < 88914985 ∧
  (2675/1000:Rat) < m.1*m.2.2-m.2.1*m.2.1))=true := by decide +kernel

theorem polarBasis (ub vb : Rat) :
 let s₁:=(-51967/393216:Rat)*ub+vb/96
 let s₂:=(45823/393216:Rat)*ub+vb/96
 (s₂,s₂-s₁)=(a.1*ub+b.1*vb,a.2*ub+b.2*vb) := by
 dsimp [a,b];congr 1 <;> grind

theorem intervalFromLeft (p e r : Rat) (he:0≤e) (h:r≤p*e) (H:p≤118220) :
 r≤118220*e := by
 have d:=Rat.mul_nonneg (show 0≤118220-p by grind) he
 grind

end LQG.Continuum.EPRLAntipodalStressMatrix
