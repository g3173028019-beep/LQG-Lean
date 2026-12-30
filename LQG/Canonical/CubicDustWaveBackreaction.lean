import Std
namespace LQG.Canonical.CubicDustWaveBackreaction
theorem dust_density (H b : Rat) :
    (3*H)^2-(H^2+(H+b)^2+(H-b)^2)=6*H^2-2*b^2 := by grind
theorem volume_identity (R T sig D A : Rat)
    (hc : 3*R+2*T-3*sig=3*D) (ha : 12*A=8*T-12*sig-3*D) :
    4*A=3*D-4*R := by grind
theorem transverse_warp (p q : Rat) :
    -2*((2*q+p^2)+(-2*q+p^2)-p^2) = -2*p^2 := by grind
theorem phase_envelope (x p : Rat) :
    (x-p)^2+(p*x+1)^2=(1+p^2)*(1+x^2) := by grind
theorem scale_bounds : 3*16*10*37^2 < 2*81*64^2 ∧ 3*170 < 2*256 := by decide +kernel
theorem negative_second_order (A E U : Rat) (h : 16*A = -3*E+4*U)
    (h0 : 0≤U) (hcap : 3*U≤2*E) : -3*E≤16*A ∧ 48*A≤ -E := by grind
theorem green_quartic (T : Rat) : 12*(T*(T^3/3)-T^4/4)=T^4 := by grind
end LQG.Canonical.CubicDustWaveBackreaction
