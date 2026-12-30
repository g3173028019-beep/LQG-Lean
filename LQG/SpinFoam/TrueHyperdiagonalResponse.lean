import Lean
namespace LQG.SpinFoam.TrueHyperdiagonalResponse
open Lean.Grind
def weights : List Int := [3030,2424,2424,1818,2828,3030,1010,1010,3030,2828,1818,2424,2424,3030]
def dq : List Int := [0,0,-5,0,-5,-5,0,0,-5,-5,0,-5,0,0]
def db : List Int := [0,0,5,0,0,0,-5,0,0,0,-5,0,0,0]
def along := (db.zip dq).map (fun p => 41*p.1-p.2)
def dotI (a b : List Int) := ((a.zip b).map fun p => p.1*p.2).sum
theorem trueLengthJet : dotI weights dq = -82820 ∧ dotI weights db = -2020 ∧
 dotI weights along=0 ∧ along=[0,0,210,0,5,5,-205,0,5,5,-205,5,0,0] := by decide

variable {K : Type} [CommRing K]
theorem mixedLock (t : K) :
 8*(70*t-171)^2*(163*t^2-769*t+769)-(163*t-365)^2*(23*t^2-528*t+831)=
 3939*(t-1)*(3*t-7)*(489*t^2-2144*t+2509) := by grind only
theorem endpointMargins (w : K) :
 23*(1-w)^2-528*(1-w)+831=326+482*w+23*w^2 ∧
 163*(1-w)^2-769*(1-w)+769=163+443*w+163*w^2 ∧
 489*(1-w)^2-2144*(1-w)+2509=854+1166*w+489*w^2 := by
 constructor
 · grind only
 · constructor <;> grind only
theorem variableEdgeCounts (k : Int) :
 (22+2*k)-(33+3*k)+(13+k)=2 :=
 by omega
#print axioms trueLengthJet
#print axioms mixedLock
end LQG.SpinFoam.TrueHyperdiagonalResponse
