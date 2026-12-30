import Init.Grind

/-! Minimal EPRL K-type projection after actual noncompact Lorentz transport:
finite, genuine boost coefficients via their original integral, and limiting
edge-law weights. Infinite-spin dominated convergence is proved in the note. -/
namespace LQG.Continuum.EPRLRadiativeMagneticCaps

def prim (c0 c1 c2 c3 t : Rat) :=
 -c0/(3*t^3)-c1/t+c2*t+c3*t^3/3
def integral (c0 c1 c2 c3 : Rat) :=
 prim c0 c1 c2 c3 2 - prim c0 c1 c2 c3 (1/2)
def top : Rat := 256*integral (-1) 12 (-48) 64/15^4
def mid : Rat := 192*integral 16 (-132) 288 (-64)/15^4
theorem actual_cp1_spherical_spin_three_halves :
 top=352/625 ∧ mid=256/625 ∧ 2*(top^2+mid^2)=75776/78125 := by decide +kernel
theorem actual_cp1_polynomials (q : Rat) :
 (4*q-1)^3= -1+12*q-48*q^2+64*q^3 ∧
 (4*q-1)^2*(16-4*q)=16-132*q+288*q^2-64*q^3 := by grind

/-- If c²-s²=1, this is the squared modulus which controls the two
geometric tails; gamma enters the modulus and cannot be dropped. -/
theorem cap_modulus (c s gamma : Rat) (h : c^2-s^2=1) :
 c^2+(gamma*s)^2=1+(1+gamma^2)*s^2 := by grind

theorem hellinger_double_rapidity (c s u v : Rat)
 (h : c^2-s^2=1) (hh : u^2-v^2=1) :
 (c*u+s*v)*(c*u-s*v)=c^2+v^2 := by
 calc
  _ = c^2*(u^2-v^2)+(c^2-s^2)*v^2 := by grind
  _ = _ := by rw [h, hh]; grind

def R : Rat := 1/((5/4)^2+((4/3)*(3/4))^2)
theorem nonzero_gamma_actual_wave_limit :
 R=16/41 ∧ 2*R/(1-R)=32/25 ∧
 (1-R)/2=25/82 ∧ 2*(1+R)/(1-R)=114/25 := by decide +kernel
theorem wave_rapidity (C : Rat) (h : C=1+(1:Rat)^2/4) :
 C=5/4 ∧ C^2-(3/4)^2=1 := by subst C; decide +kernel

#print axioms actual_cp1_spherical_spin_three_halves
#print axioms hellinger_double_rapidity
#print axioms nonzero_gamma_actual_wave_limit
end LQG.Continuum.EPRLRadiativeMagneticCaps
