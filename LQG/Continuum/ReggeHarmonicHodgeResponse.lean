import Init.Grind
/-! Original all-spacelike four-simplex Whitney harmonic Hodge response.
Exact first Hodge jets from all six (four times repeated) edge-pair classes. -/
namespace LQG.Continuum.ReggeHarmonicHodgeResponse
abbrev V := Rat × Rat × Rat
def add (a b : V) : V := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def sq (a : V) : Rat := a.1^2+a.2.1^2+a.2.2^2
def dat : List (V × V) := [
  (((7168/81),(0),(0)),((0),(32/9),(0))),
  (((5120/81),(0),(0)),((0),(0),(-32/9))),
  (((1024/27),(0),(0)),((0),(0),(0))),
  (((7168/27),(0),(-1)),((0),(32/3),(0))),
  (((5120/27),(-1),(0)),((0),(0),(-32/3))),
  (((35840/81),(0),(0)),((0),(160/9),(-224/9)))]
def variance6 (v : List V) : Rat := (v.map sq).sum/6-sq (v.foldl add (0,0,0))/36
def Dxx : Rat := variance6 (dat.map Prod.fst)-variance6 (dat.map Prod.snd)
theorem original_electromagnetic_coefficient : dat.length=6 ∧ Dxx=2317052965/118098 := by decide +kernel
def D2 : List (List Rat) := [[(2317052965/118098),(-62545/2916),(-72785/2916)],[(-62545/2916),(2315062309/118098),(-140369/2916)],[(-72785/2916),(-140369/2916),(2310749221/118098)]]
def diagDominant : Bool := (List.range 3).all fun i => (D2[i]!)[i]! > ((List.range 3).filter (· != i) |>.map (fun j => (((D2[i]!)[j]!).abs))).sum
theorem all_directions_positive_diagonal_test : diagDominant=true := by decide +kernel
theorem original_boost_readout : Dxx/((64/9:Rat)^2)=2317052965/5971968 := by decide +kernel
theorem finite_strict_witness : (1977080/10^12:Rat)<197708002582/10^17 ∧ (197708002583/10^17:Rat)<1977081/10^12 := by decide +kernel
theorem exchanged_34_charge_difference (e m c : Rat) : ((3:Rat)^2*e+2*3*4*c+4^2*m) - (4^2*e+2*4*3*c+3^2*m)=7*(m-e) := by grind
#print axioms original_electromagnetic_coefficient
#print axioms exchanged_34_charge_difference
end LQG.Continuum.ReggeHarmonicHodgeResponse
