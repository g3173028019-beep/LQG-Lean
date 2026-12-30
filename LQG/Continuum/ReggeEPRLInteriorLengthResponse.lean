import Init.Grind
/-! Relative phase from genuine coherent source insertions, not the
absolute/undefined phase of a spin-foam amplitude. Includes the exact
one-dimensional ambiguity of uncalibrated center versus deficit response. -/
namespace LQG.Continuum.ReggeEPRLInteriorLengthResponse
structure Z where
 re : Rat
 im : Rat
def mag (u : Z) := u.re^2+u.im^2
def plus (u v : Z) : Z := ⟨u.re+v.re,u.im+v.im⟩
def minus (u v : Z) : Z := ⟨u.re-v.re,u.im-v.im⟩
def timesI (u : Z) : Z := ⟨-u.im,u.re⟩
def crossRe (v u : Z) := v.re*u.re+v.im*u.im
def crossIm (v u : Z) := v.im*u.re-v.re*u.im
theorem physical_polarization (u v : Z) :
 mag (plus u v)-mag u-mag v=2*crossRe v u ∧
 mag (plus u (timesI v))-mag u-mag v= -2*crossIm v u := by
 cases u;cases v; dsimp [mag,plus,timesI,crossRe,crossIm];constructor <;> grind
theorem both_cosets_visibility (u v x y : Z) :
 crossRe (plus u v) (plus x y)+crossRe (minus u v) (minus x y)=2*(crossRe u x+crossRe v y) ∧
 crossIm (plus u v) (plus x y)+crossIm (minus u v) (minus x y)=2*(crossIm u x+crossIm v y) := by
 cases u;cases v;cases x;cases y;dsimp [crossRe,crossIm,plus,minus];constructor <;> grind
/-- E(Bt)=-t and D(Bt)=0: a compensating shift of center and
deficit along their corresponding directions leaves visibility. -/
theorem blind_pair_shift (mu ex delta t : Rat) :
 (mu-delta*t)-(ex-delta*t)=mu-ex := by grind
#print axioms physical_polarization
#print axioms both_cosets_visibility
end LQG.Continuum.ReggeEPRLInteriorLengthResponse
