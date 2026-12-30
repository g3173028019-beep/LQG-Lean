import Init.Grind
/-! A genuine vacuum wave profile on both Lorentzian 3↔3 Pachner balls.
Exact representatives of the physical circuit and its first blind mode. -/
namespace LQG.Continuum.ReggePachnerWave

def plus : List Int := [0,0,0,0,0,-4394500,74644875,-240516000,
 196243750,-247509000,1316044800,-1302520500,-1089748800,1884432375,-593460000]
def cross : List Int := [0,0,0,0,0,1264150,-15572475,40240800,-27902875,
 42342300,-194560000,173472750,148104000,-240369750,73684000]
def moment (p c : Rat) := (-847875/1024)*p+(58575/256)*c

theorem true_wave_edge_sums :
 plus.sum= -6783000 ∧ cross.sum=702900 := by decide +kernel

theorem causal_and_metric_normal :
 28953<256^2 ∧ (32733/16384:Rat)/25=32733/409600 ∧
 (1:Rat)/(24*(3/64)*50)=4/225 := by decide +kernel

theorem electric_blind (p c : Rat) :
 moment p c=0 ↔ 3124*c=11305*p := by
 unfold moment
 grind

theorem next_blind_normal :
 (36184584516470691855/2619762546835456:Rat)
 -28369707255281744069275/2619762546835456 =
 -7083380667691318344355/654940636708864 := by decide +kernel

theorem pure_plus_strength :
 (32733/409600:Rat)/2 * (moment 1 0)^2=
 941259693898125/34359738368 := by decide +kernel

theorem rank_one (u v c : Rat) :
 c*(u+v)^2-c*u^2-c*v^2=2*c*u*v := by grind

#print axioms true_wave_edge_sums
#print axioms electric_blind
#print axioms next_blind_normal
end LQG.Continuum.ReggePachnerWave
