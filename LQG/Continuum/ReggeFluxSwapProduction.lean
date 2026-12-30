import Init.Grind
/-! The fixed macroscopic time readout is per selected quantum mode.
Regge spatial refinement and smooth-base Lorentzian evolution are separate. -/
namespace LQG.Continuum.ReggeFluxSwapProduction
theorem equal_source : (3:Rat)^2+4^2=4^2+3^2 := by decide +kernel
theorem actual_frequency_profiles (s:Rat) :
 3^2+(5+4-3^2)*s=9 ∧ 4^2+(5+3-4^2)*s=16-8*s := by grind
theorem tail_majorant (k:Nat) (hk:1≤k) :
 (8*k^2+32)+(k^2+8)≤16*(k+1)*(k+2) := by grind
def uLo : Rat := (747751434334410259/1000000000000000000:Rat)
def uHi : Rat := (37387571716720513/50000000000000000:Rat)
def duLo : Rat := (-1905822121650578357/1000000000000000000:Rat)
def duHi : Rat := (-476455530412644589/250000000000000000:Rat)
def vLo : Rat := (233366016939487123/1000000000000000000:Rat)
def vHi : Rat := (58341504234871781/250000000000000000:Rat)
def dvLo : Rat := (742554085462207401/1000000000000000000:Rat)
def dvHi : Rat := (371277042731103701/500000000000000000:Rat)
def w0Lo : Rat := (2828427124746190097/1000000000000000000:Rat)
def w0Hi : Rat := (1414213562373095049/500000000000000000:Rat)
def wfLo : Rat := (583095189484530047/200000000000000000:Rat)
def wfHi : Rat := (728868986855662559/250000000000000000:Rat)
def bLo : Rat := (9281676445896449/500000000000000000:Rat)
def bHi : Rat := (18563352891792899/1000000000000000000:Rat)
def aLo : Rat := (79791204540352389/1000000000000000000:Rat)
def aHi : Rat := (7979120454035239/100000000000000000:Rat)
def pLo : Rat := (8246211251235321099/1000000000000000000:Rat)
def pHi : Rat := (82462112512353211/10000000000000000:Rat)
def nLo : Rat := (406928357/2000000000000:Rat)
def nHi : Rat := (1017320893/5000000000000:Rat)
theorem finite_mode_separation :
 0<aLo ∧ 0<bLo ∧ 0<pLo ∧ nLo<(aLo^2+bLo^2)/(4*pHi) ∧
 (aHi^2+bHi^2)/(4*pLo)<nHi ∧ 0<nLo := by decide +kernel
#print axioms finite_mode_separation
end LQG.Continuum.ReggeFluxSwapProduction
