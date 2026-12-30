import Std

/-! Exact finite algebra for the true non-LRS Bianchi-II
Kasner basin near the full overlapping wall/bounce family.
Analytic bootstrap and two-ended scattering in the paired note. -/
namespace LQG.Phenomenology.BianchiIITriaxialKasnerBasin
open Std Lean.Grind

-- Actual h_i in terms of D and Theta; leading D_i=b_j+b_k.
theorem leading_directional_rate (k1 k2 k3 : Rat) :
    ((k1+k3)+(k1+k2)-(k2+k3))/2=k1 := by grind

-- The common physical phase impulse has no quadratic term (Euler).
theorem quadratic_common_impulse_cancels (b1 b2 b3 : Rat) :
    -(b1*b2+b1*b3+b2*b3)+
      (b1*(b2+b3)+b2*(b1+b3)+b3*(b1+b2))/2=0 := by grind

-- (v b_i)'=v[Q+2s_i L], s=(-1,+1,+1).
theorem wall_difference_impulse (v Q L : Rat) :
    v*(Q-2*L)-v*(Q+2*L)= -4*v*L := by grind

theorem transverse_conservation (v Q L : Rat) :
    v*(Q+2*L)-v*(Q+2*L)=0 := by grind

-- In the contracting end the physical small phases are π−b_i.
theorem past_difference_orientation (v pi b1 b2 : Rat) :
    v*(b1-b2)= -(v*(pi-b1)-v*(pi-b2)) := by grind

theorem wall_scattering_sum (Kp Km J : Rat)
    (h:Kp-(-Km)= -4*J) : Kp+Km= -4*J := by grind

theorem strict_wall_scattering_sum (Kp Km J : Rat)
    (h:Kp+Km= -4*J) (hj:0<J) : Kp+Km<0 := by grind

theorem transverse_relative_clock (Sp Sm kp km pp pm K P : Rat)
    (hp:Sp*kp=K) (hm:Sm*km= -K) (hphi:Sp*pp=P) (hphi2:Sm*pm= -P)
    (hs:Sp≠0) (ht:Sm≠0) :
      kp*pm=km*pp := by grind

-- Classical Kasner normalization of genuine actual limiting momenta.
theorem kasner_generalized_square (K1 K2 K3 S d : Rat)
    (hs:S=K1+K2+K3) (hd:K1*K2+K1*K3+K2*K3=d) :
    K1*K1+K2*K2+K3*K3=S*S-2*d := by grind

end LQG.Phenomenology.BianchiIITriaxialKasnerBasin
#print axioms LQG.Phenomenology.BianchiIITriaxialKasnerBasin.quadratic_common_impulse_cancels
#print axioms LQG.Phenomenology.BianchiIITriaxialKasnerBasin.wall_difference_impulse
#print axioms LQG.Phenomenology.BianchiIITriaxialKasnerBasin.transverse_relative_clock
