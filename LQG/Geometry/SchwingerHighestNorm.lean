import LQG.Geometry.SchwingerFockAdjoint
/-! Squared Fock norms of the ACTUAL unequal-spin highest waves and the
ratio in the next cut, without Vandermonde or a continuous integral. -/
namespace LQG.Geometry.SchwingerHighestNorm
open Lean.Grind Std LQG.Geometry.SchwingerFockAdjoint
def norm2 (a b r:Nat):Rat:=
 power (fun u=>power (inner u) r (seed a b)) r (seed a b)

theorem power_linear (s:Nat) (f g:Test) (a b:Rat) (m:M):
 power (fun u=>a*f u+b*g u) s m=a*power f s m+b*power g s m := by
 induction s generalizing m with
 | zero=>rfl
 | succ s ih=>change _-_=_*(_-_)+_*(_-_);rw [ih,ih];grind

theorem power_diff (s:Nat) (f g:Test) (m:M):
 power (fun u=>f u-g u) s m=power f s m-power g s m := by
 induction s generalizing m with
 | zero=>rfl
 | succ s ih=>change _-_=(_-_)-(_-_);rw [ih,ih];grind

theorem power_scale (s:Nat) (f:Test) (a:Rat) (m:M):
 power (fun u=>a*f u) s m=a*power f s m := by
 induction s generalizing m with
 | zero=>rfl
 | succ s ih=>change _-_=a*(_-_);rw [ih,ih];grind

theorem move_out (f:Test) (s:Nat) (m:M):power f (s+1) m=power (add f) s m := by
 induction s generalizing m with
 | zero=>rfl
 | succ s ih=>change _-_= _-_;rw [ih,ih]

theorem kernel_step (a b r:Nat) (m:M):
 add (fun u=>power (inner u) (r+1) (seed a b)) m=
 ((r:Rat)+1)*((a:Rat)+(b:Rat)+(r:Rat)+2)*power (inner m) r (seed a b) := by
 let s:=seed a b
 change power (inner (xw m)) (r+1) s-power (inner (yz m)) (r+1) s=_
 rw [←power_diff]
 have eq:(fun u=>inner (xw m) u-inner (yz m) u)=remove (inner m):=funext (adjoint m)
 rw [eq];exact singlet_annihilator _ _ _ _

theorem norm_start (a b:Nat):norm2 a b 0=fac a*fac b := by
 simp [norm2,power,inner,SchwingerFockAdjoint.measure,seed,fac]

theorem norm_step (a b r:Nat):
 norm2 a b (r+1)=((r:Rat)+1)*((a:Rat)+(b:Rat)+(r:Rat)+2)*norm2 a b r := by
 unfold norm2
 rw [move_out (fun u=>power (inner u) (r+1) (seed a b)) r]
 rw [show add (fun u=>power (inner u) (r+1) (seed a b))=
          fun m=>((r:Rat)+1)*((a:Rat)+(b:Rat)+(r:Rat)+2)*power (inner m) r (seed a b) from funext (kernel_step a b r)]
 apply power_scale

theorem fac_positive (n:Nat):0<fac n := by
 induction n with
 | zero=>decide
 | succ n ih=>have p:=OrderedRing.natCast_nonneg (R:=Rat) (a:=n);exact OrderedRing.mul_pos (show 0<(n:Rat)+1 by grind) ih

theorem genuine_positive (a b r:Nat):0<norm2 a b r := by
 induction r with
 | zero=>rw [norm_start];exact OrderedRing.mul_pos (fac_positive a) (fac_positive b)
 | succ r ih=>
   rw [norm_step]
   have a0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=a);have b0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=b)
   have r0:=OrderedRing.natCast_nonneg (R:=Rat) (a:=r)
   exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind) (by grind)) ih

/-- Current highest wave has (r+1) determinants and residual powers
a,b. Raising changes it to (r) determinants and residual a+1,b+1.
The true norm ratio, including the cut-irrep dimension factors. -/
theorem neighbor_ratio (a b r:Nat):
 let d:Rat:=(a:Rat)+(b:Rat)
 ((r:Rat)+1)*(d+2)*(d+3)*norm2 (a+1) (b+1) r =
 ((a:Rat)+1)*((b:Rat)+1)*(d+(r:Rat)+3)*norm2 a b (r+1) := by
 let d:Rat:=(a:Rat)+(b:Rat)
 induction r with
 | zero=>
   simp only [norm_start,norm_step,Semiring.natCast_zero,fac];grind
 | succ r ih=>
   change ((r:Rat)+1)*(d+2)*(d+3)*norm2 (a+1) (b+1) r=((a:Rat)+1)*((b:Rat)+1)*(d+(r:Rat)+3)*norm2 a b (r+1) at ih
   rw [norm_step (a+1) (b+1) r,norm_step a b (r+1)]
   simp only [Semiring.natCast_succ]
   change _=((a:Rat)+1)*((b:Rat)+1)*(d+((r:Rat)+1)+3)*( _ * _ *norm2 a b (r+1))
   calc _=(((r:Rat)+1)+1)*(d+(r:Rat)+4)*(((r:Rat)+1)*(d+2)*(d+3)*norm2 (a+1) (b+1) r):=by dsimp [d];grind
        _=_:=by rw [ih];dsimp [d];grind
#print axioms norm_step
#print axioms neighbor_ratio
end LQG.Geometry.SchwingerHighestNorm
