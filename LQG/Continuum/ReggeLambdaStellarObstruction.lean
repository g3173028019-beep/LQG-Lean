import Init.Grind
/-! A cosmological term removes every regular all-spacelike 1→5 branch
near an explicit Lorentz simplex when flat daughter building blocks are
used. Polynomial core of the all-placements contradiction. -/
namespace LQG.Continuum.ReggeLambdaStellarObstruction

def cubic (s m c x : Rat) := s*x^3-m*x^2+x-c
def chord (s m a b : Rat) := s*(a^2+a*b+b^2)-m*(a+b)+1

theorem first_difference (s m k a b : Rat) :
 cubic s m k a-cubic s m k b=(a-b)*chord s m a b := by
 unfold cubic chord
 grind

theorem second_difference (s m a b c : Rat) :
 chord s m a b-chord s m a c=(b-c)*(s*(a+b+c)-m) := by
 unfold chord
 grind

theorem four_roots_force_collision (s m k a b c d : Rat)
 (hs : s≠0) (ha : cubic s m k a=0) (hb : cubic s m k b=0)
 (hc : cubic s m k c=0) (hd : cubic s m k d=0)
 (hab : a≠b) (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) :
 c=d := by
 have zeroChord (x : Rat) (hx : cubic s m k x=0) (hne : a≠x) :
     chord s m a x=0 := by
   have h := first_difference s m k a x
   rw [ha,hx] at h
   grind
 have b0 := zeroChord b hb hab
 have c0 := zeroChord c hc hac
 have d0 := zeroChord d hd had
 have u := second_difference s m a b c
 have v := second_difference s m a b d
 rw [b0,c0] at u
 rw [b0,d0] at v
 grind

theorem actual_symmetric_parent :
 (64/9:Rat)*(1-3*(1/4)^2)/16=13/36 ∧
 (8/3:Rat)*(1/4)/4=1/6 ∧ (17421/21911761:Rat)>0 := by decide +kernel

theorem exchange_potential (h r e : Rat) (hr : h*r=e) :
 h*r^2/2-e*r= -e*r/2 := by grind

#print axioms four_roots_force_collision
#print axioms exchange_potential
end LQG.Continuum.ReggeLambdaStellarObstruction
