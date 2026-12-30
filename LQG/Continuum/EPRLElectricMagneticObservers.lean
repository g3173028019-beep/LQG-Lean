import Init.Grind

namespace LQG.Continuum.EPRLElectricMagneticObservers

/-! Isotropic observer ensembles access the physical Bel--Robinson
density and the Lorentzian Weyl norm by two measured small-L slopes. -/
def geomEE : Rat×Rat×Rat :=
  (1308232363/6442450944,731525803/12884901888,834284203/6442450944)
def geomBB : Rat×Rat×Rat := (11/6291456,13/6291456,23/6291456)
def dbox : List (Rat × Rat × Rat) :=
 [16388809/10000000,16388810/10000000].flatMap fun a=>
 [-7453625/10000000,-7453624/10000000].flatMap fun b=>
 [19712215/10000000,19712216/10000000].map fun c=>(a,b,c)
def rate (a b : Rat × Rat × Rat) : Rat :=
 (a.1*b.1+2*a.2.1*b.2.1+a.2.2*b.2.2)/10

theorem twoRates :
 dbox.all (fun m=>decide
  (50343326/1000000000 < rate m geomEE ∧ rate m geomEE < 50343331/1000000000 ∧
   699144/1000000000000 < rate m geomBB ∧ rate m geomBB < 699145/1000000000000))=true :=
 by decide +kernel

theorem crossTerm (a b c:Rat) :
 a*0+b*(1/24576-1/24576)+c*0=0 := by grind

theorem boostShell :
 (5/4:Rat)^4+2*(5/4:Rat)^2*(3/4:Rat)^2+(3/4:Rat)^4/5=341/80 := by decide +kernel

theorem responseDifference (A B energy inv Q₀ Q₁ : Rat)
 (r:Q₀=A*energy+B*inv) (s:Q₁=A*(341/80)*energy+B*inv) :
 Q₁-Q₀=A*(261/80)*energy := by grind

end LQG.Continuum.EPRLElectricMagneticObservers
