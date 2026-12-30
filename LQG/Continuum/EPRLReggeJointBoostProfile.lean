import Init.Grind

/-! The two genuine macroscopic boosts of the first Lorentzian Regge
simplex. Fourier integration on the physical heavy K5 flows leaves one
relative profile; the aligned common boost costs no leading action. -/
namespace LQG.Continuum.EPRLReggeJointBoostProfile

theorem split_flow_variance (l m q u : Rat) (hl : l+m=1) :
 l*(q+m*u)^2+m*(q-l*u)^2=q^2+l*m*u^2 := by
 have hm : m=1-l := by grind
 rw [hm]
 grind

theorem joined_flow_variance (q v : Rat) :
 ((q+v)^2+(q-v)^2)/2=q^2+v^2 := by grind
theorem conjugate_chirps (a c g : Rat) :
 (a+c)^2+g^2*(a-c)^2=4*a*c+(1+g^2)*(a-c)^2 := by grind

def densityRatio (a c g : Rat) := 4*a*c/((a+c)^2+g^2*(a-c)^2)
theorem physical_joint_rapidities :
 densityRatio 1 1 (4/3)=1 ∧ densityRatio (1/4) (1/4) (4/3)=1 ∧
 densityRatio (1/4) 1 (4/3)=16/41 ∧ (7/24:Rat)*(17/24)=119/576 := by decide +kernel
#print axioms split_flow_variance
#print axioms conjugate_chirps
end LQG.Continuum.EPRLReggeJointBoostProfile