import LQG.Kinematics.PolymerGaussianTaylorMoments
/-! The next, genuinely different spatial scale: a neutral, dipole-free
triplet (+q,−2q,+q) couples to a scalar Hessian, not the gradient. Its
exponent has a finite nonzero limit at h~r^{3/2}. Compute the sign-aware
finite-r error directly from the full Gaussian covariance form. -/
namespace LQG.Kinematics.Polymer.Spatial.Heat
open Lean.Grind Cluster Polymer.Window
variable {R:Type} [CommRing R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {E:R→R}(A:Angular E)(B:ExponentialBounds E)
theorem cubic_moment (ft:FTC A):35*A.avg (powers v 3)=16:=by
 have p:=all_moments A ft 3
 dsimp [denominator,fourFactorial,val,Matter.Binary.countK] at p;grind
include B in
theorem third_sandwich (ft:FTC A)(ρ:R)(p:0≤ρ)
 (cubic:∀x:R,0≤x→6*(1-E x)≤6*x-3*x*x+x*x*x):
 let D:=A.avg (loss ρ)
 0≤105*D-70*ρ+28*ρ*ρ ∧ 105*D-70*ρ+28*ρ*ρ≤8*ρ*ρ*ρ:=by
 obtain ⟨_,_,L,_⟩:=covariance_bounds A B ρ p
 obtain ⟨m1,m2⟩:=moments A;have m3:=cubic_moment A ft
 have k:=A.order (.scale 6 (loss ρ)) (.add (.add (.scale (6*ρ) v) (.scale (-(3*ρ*ρ)) v2))
   (.scale (ρ*ρ*ρ) (powers v 3))) (by
   intro u hu ku;have w:=weight u hu ku
   have q:=cubic _ (OrderedRing.mul_nonneg p w.1)
   dsimp [value,loss,v2,v,u2,powers];grind)
 rw [A.scal,A.add,A.add,A.scal,A.scal,A.scal] at k
 have e:(35:R)*(6*ρ*A.avg v+ -(3*ρ*ρ)*A.avg v2+ρ*ρ*ρ*A.avg (powers v 3))=
       140*ρ-56*ρ*ρ+16*ρ*ρ*ρ:=by
   calc _=70*ρ*(3*A.avg v)-7*ρ*ρ*(15*A.avg v2)+ρ*ρ*ρ*(35*A.avg (powers v 3)):=by grind
        _=_:=by rw [m1,m2,m3];grind
 have lin:=OrderedRing.mul_nonneg (show (0:R)≤35 by grind) (show 0≤
   (6*ρ*A.avg v+ -(3*ρ*ρ)*A.avg v2+ρ*ρ*ρ*A.avg (powers v 3))-6*A.avg (loss ρ) by grind)
 change 0≤105*A.avg (loss ρ)-70*ρ+28*ρ*ρ ∧ _;constructor <;> grind
/- Let η=r², ρ=h²/(4r²), P = h⁴/r⁶, J=h⁶/r⁸. The covariance of
the three-site charge is exactly Q=2 q² H /η [4 d(ρ)−d(4ρ)].
No assumption of pairwise independent Fock charges is used. -/
include B in
theorem triplet (ft:FTC A)(ρ η H q P J Q:R)(hρ:0≤ρ)(pη:0<η)(hp:0≤H)
 (cubic:∀x:R,0≤x→6*(1-E x)≤6*x-3*x*x+x*x*x)
 (amp:η*P=16*ρ*ρ)(rem:η*J=64*ρ*ρ*ρ)
 (form:η*Q=2*q*q*H*(4*A.avg (loss ρ)-A.avg (loss (4*ρ)))):
 -(16*H*q*q*J)≤105*Q-42*H*q*q*P ∧ 105*Q-42*H*q*q*P≤H*q*q*J:=by
 obtain ⟨u,v⟩:=third_sandwich A B ft ρ hρ cubic
 obtain ⟨s,t⟩:=third_sandwich A B ft (4*ρ) (by grind) cubic
 let e:=105*A.avg (loss ρ)-70*ρ+28*ρ*ρ
 let f:=105*A.avg (loss (4*ρ))-70*(4*ρ)+28*(4*ρ)*(4*ρ)
 let G:=H*q*q
 have sq:0≤q*q:=by
   by_cases hq:0≤q
   · exact OrderedRing.mul_nonneg hq hq
   · have n:0≤ -q:=by grind
     have zz:=OrderedRing.mul_nonneg n n;grind
 have g0:0≤G:=by have z:=OrderedRing.mul_nonneg hp sq;dsimp [G];grind
 have ec:0≤e ∧ e≤8*ρ*ρ*ρ:=⟨u,v⟩
 have fc:0≤f ∧ f≤512*ρ*ρ*ρ:=⟨s,by dsimp [f];grind⟩
 have posL:=OrderedRing.mul_nonneg g0 (show 0≤8*e-2*f+1024*ρ*ρ*ρ by grind)
 have posU:=OrderedRing.mul_nonneg g0 (show 0≤64*ρ*ρ*ρ-(8*e-2*f) by grind)
 have eq:η*(105*Q-42*G*P)=G*(8*e-2*f):=by
   calc _=105*(η*Q)-42*G*(η*P):=by grind
        _=_:=by rw [form,amp];dsimp [G,e,f];grind
 have a:=cancel_pos pη (show 0≤η*(105*Q-42*G*P+16*G*J) by
   have w:η*(105*Q-42*G*P+16*G*J)=G*(8*e-2*f+1024*ρ*ρ*ρ):=by
     calc _=η*(105*Q-42*G*P)+16*G*(η*J):=by grind
          _=_:=by rw [eq,rem];grind
   rw [w];exact posL)
 have b:=cancel_pos pη (show 0≤η*(G*J-(105*Q-42*G*P)) by
   have w:η*(G*J-(105*Q-42*G*P))=G*(64*ρ*ρ*ρ-(8*e-2*f)):=by
     calc _=G*(η*J)-η*(105*Q-42*G*P):=by grind
          _=_:=by rw [eq,rem];grind
   rw [w];exact posU)
 dsimp [G] at a b;constructor <;> grind
#print axioms third_sandwich
#print axioms triplet
end LQG.Kinematics.Polymer.Spatial.Heat
