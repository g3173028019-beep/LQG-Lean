import Init.Grind

namespace LQG.Continuum.EPRLReggeVacuumSpinObstruction

def signedTotals (magnitudes : List Int) : List Int :=
  magnitudes.foldl (fun acc a => acc.flatMap (fun s => [s+a,s-a])) [0]

def hardWedges : List Int := [72373042,68032497,63119458,56982952]
def thinWedges : List Int := [31136214,31455809,32476808,35368795]

theorem allHardOrientations :
    (signedTotals hardWedges).length=16 ∧
    (signedTotals hardWedges).all (fun t =>
      decide (1795961 ≤ t.natAbs ∧ t.natAbs ≤ 260507949)) = true := by decide +kernel

theorem allThinOrientations :
    (signedTotals thinWedges).length=16 ∧
    (signedTotals thinWedges).all (fun t =>
      decide (2572392 ≤ t.natAbs ∧ t.natAbs ≤ 130437626)) = true := by decide +kernel

theorem enclosureBudget (a b c d : Rat) (a0 : -1≤a) (a1 : a≤1)
    (b0 : -1≤b) (b1 : b≤1) (c0 : -1≤c) (c1 : c≤1) (d0 : -1≤d) (d1 : d≤1) :
    -4≤a+b+c+d ∧ a+b+c+d≤4 := by grind

theorem physicalImmirziGap :
    (239/100000:Rat)<(4/3)*(1795961-4)/10^9 ∧
    (4/3:Rat)*(260507949+4)/10^9<35/100 ∧
    (2572392-4:Rat)/10^9>257/100000 := by decide +kernel

end LQG.Continuum.EPRLReggeVacuumSpinObstruction
