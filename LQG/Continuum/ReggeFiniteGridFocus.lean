import LQG.Continuum.ReggeCommensurateBeam
/-! A resolved finite-pitch optical experiment. The strengths of
the two impulses are 1,2 and the flight interval is 1/2. Three
parallel rays of unit aperture see a central-reference area whose
first zero is algebraic of degree two. No unsampled continuum
assumption or division at the focus is used in the identity. -/
namespace LQG.Continuum.NullBeam
open Lean.Grind Std NullWaveTrain
variable {R:Type}[CommRing R]
theorem half_pitch_polynomial {t h:R}{w z:R→R}(half:2*t=1)
 (W:Shift w t)(Z:Shift z t)(H:R):
 4*gridArea t t h t H w z=3-4*H-16*H^2:=by
 have unit:Shift w 1:=by
   have e:t+t=1:=by grind
   rw [←e];exact shift_plus W W
 have es:1+2*t*t=t+t+t:=by
   have f:=congrArg (fun r=>r*t) half
   grind
 have et:1-2*t*t=t:=by
   have f:=congrArg (fun r=>r*t) half
   grind
 have P:Shift z (1+2*t*t):=by rw [es];exact shift_plus (shift_plus Z Z) Z
 have M:Shift z (1-2*t*t):=by rw [et];exact Z
 rw [commensurate_aperture _ _ _ _ _ _ _ unit P M]
 rw [caustic_polynomial]
 have b:4*t=2:=by grind
 rw [half,b]
 have f:=congrArg (fun r=>r*t) half
 have g:=congrArg (fun r=>r*H) half
 have k:=congrArg (fun r=>r*H^2) f
 grind
theorem focus_square {t h H:R}{w z:R→R}(half:2*t=1)
 (W:Shift w t)(Z:Shift z t):
 16*gridArea t t h t H w z=13-(8*H+1)^2:=by
 have p:=half_pitch_polynomial (h:=h) half W Z H;grind
/-- H and K are genuine physical screen locations. Positive determinant
at H=3/10 and negative determinant at K=1/3 bracket the finite
three-ray degeneracy itself, not just the ideal smooth ray map. -/
theorem rational_bracket [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
 {t h H K:R}{w z:R→R}(half:2*t=1)(W:Shift w t)(Z:Shift z t)
 (left:10*H=3)(right:3*K=1):
 0<gridArea t t h t H w z ∧ gridArea t t h t K w z<0:=by
 have h1:=half_pitch_polynomial (h:=h) half W Z H
 have h2:=half_pitch_polynomial (h:=h) half W Z K
 have h3:=congrArg (fun r=>r*H) left
 have h4:=congrArg (fun r=>r*K) right
 have pos:0<(1:R):=OrderedRing.zero_lt_one
 grind
/-- Nonnegative roots are unique, even though the ideal determinant
also has a negative root. -/
theorem positive_root_unique [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
 {t h H K:R}{w z:R→R}(half:2*t=1)(W:Shift w t)(Z:Shift z t)
 (hn:0≤H)(kn:0≤K)(hor:gridArea t t h t H w z=0)(kor:gridArea t t h t K w z=0):H=K:=by
 have p:=focus_square (h:=h) (H:=H) half W Z
 have q:=focus_square (h:=h) (H:=K) half W Z
 have one:0<(1:R):=OrderedRing.zero_lt_one
 have strict:0<64*(H+K)+16:=by grind
 have no:∀s:R,0<s→s*(64*(H+K)+16)≠0:=by
   intro s sp;have pos:=OrderedRing.mul_pos sp strict;grind
 have x:=no (H-K);have y:=no (K-H);grind
#print axioms half_pitch_polynomial
#print axioms rational_bracket
#print axioms positive_root_unique
end LQG.Continuum.NullBeam
