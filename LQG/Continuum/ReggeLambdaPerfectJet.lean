import Init.Grind
/-! Explicit repaired constant-curvature rod and action 2-jet of one
actual five-simplex stellar family, compared to the naive volume term. -/
namespace LQG.Continuum.ReggeLambdaPerfectJet

theorem first_rods :
 (2459741440/307706859723:Rat)-(276871512064/2557006206510405)=
 31461434315606272/3989782017558401935 := by decide +kernel

theorem area_fix :
 ((-4943983261/786432:Rat)-(368688683386011/268435456)/3) /
 (-3989782017558401935/68719476736)=2459741440/307706859723 := by decide +kernel

theorem raw_five_cell_repair :
 ((-3542495441342229582015/107551342713634816:Rat)
  -3*(10148172554065/67312929792))/18 =
 -3591139123365221725375/1935924168845426688 := by decide +kernel

theorem radial_cancellation :
 (-3989782017558401935/68719476736:Rat)*(2459741440/307706859723)^2/2 =
 -3591139123365221725375/1935924168845426688 := by decide +kernel

theorem no_single_rescaling :
 (373751322245275/5062638859264:Rat)≠1317475142423853643/4820097756221440 := by decide +kernel

theorem cosgram (a b c : Rat) :
 24*(5*a^2/24+5*b^2/24+c^2/24+a*b/4-(a+b)*c/4)
 =5*(a^2+b^2)+6*a*b-6*c*(a+b)+c^2 := by grind

#print axioms first_rods
#print axioms raw_five_cell_repair
#print axioms radial_cancellation
end LQG.Continuum.ReggeLambdaPerfectJet
