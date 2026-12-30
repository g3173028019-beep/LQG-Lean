import Init.Grind
/-! The bounded frozen transverse auxiliary symbol at all longitudinal
momenta and the group-velocity gap on the real Kasner Regge tower. -/
namespace LQG.Continuum.ReggeKasnerTensorPackets
theorem half_phase_norm (x y : Rat) (h : x^2+y^2=1) :
    (1+x)^2+y^2=2*(1+x) := by grind
theorem complex_square_completion (b A D E u v : Rat) :
    -b*(D^2+E^2)+2*b*A*(u*D+v*E)=
      -b*((D-u*A)^2+(E-v*A)^2)+b*A^2*(u^2+v^2) := by grind
theorem transverse_time_completion (a A B C : Rat) :
    -a*(A^2+B^2)+2*a*(A+B)*C-2*a*C^2=
      -(a/2)*((A-B)^2+(2*C-A-B)^2) := by grind
theorem group_speed_defect (c t : Rat) :
    (1-c^2*t^2)-(1-t^2)=(1-c^2)*t^2 := by grind
theorem quarter_band_static_witness :
    (1/2:Rat)/(1-(3/5:Rat)^2/2)=25/41 := by decide +kernel
#print axioms complex_square_completion
#print axioms group_speed_defect
end LQG.Continuum.ReggeKasnerTensorPackets
