import LQG.Geometry.FourFaceFourthReturns
/-! A finite difference certificate for the fourth return trace. Its
denominators are true spin labels (odd integers); the negative value in
the k=0 cell is harmless, never a pole. Arithmetic identity verified
symbolically in the kernel rather than by testing finitely many spins. -/
namespace LQG.Geometry.FourthReturnPrimitive
open Lean.Grind LQG.Geometry.FourFaceVolumeTrace
open LQG.Geometry.FourFaceMeanSquareVolume LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 5500000
def coeff0 (x:Rat) := 3*(1155*x^14+1925*x^13-1645*x^12+1785*x^11+12775*x^10-5495*x^9-25965*x^8+
 10235*x^7+28661*x^6-9213*x^5-14811*x^4+2799*x^3+4665*x^2-933*x-933)
def coeff1 (x:Rat) := -156*(105*x^12+140*x^11-70*x^10+105*x^9+445*x^8-170*x^7-468*x^6+
 149*x^5+313*x^4-82*x^3+120*x^2-101*x-101)
def coeff2 (x:Rat) := 1430*(21*x^10+21*x^9-3*x^8+12*x^7+36*x^6-12*x^5-2*x^4-5*x^3+57*x^2-31*x-31)
def coeff3 (x:Rat) := -572*(45*x^8+30*x^7+6*x^6+12*x^5+44*x^4-16*x^3+90*x^2-53*x-53)
def coeff4 (x:Rat) := 1001*(9*x^6+3*x^5+x^4+x^3+15*x^2-7*x-7)
def numerator (b x:Rat) := x*(x+1)*(coeff0 x+b*coeff1 x+b^2*coeff2 x+b^3*coeff3 x+b^4*coeff4 x)
def lo (x:Rat) := 2*x-1
def hi (x:Rat) := 2*x+1
def en (b x:Rat) := (x^2*(b-x^2))^2
def denom (x:Rat) := 15015*lo x*(hi x)^2
def integral (b x:Rat) := numerator b x/denom x

theorem rational_certificate (b x:Rat) :
 lo x*hi x*numerator b (x+1)-(hi (x+1))^2*numerator b x=
 30030*lo x*(en b (x+1))^2+60060*hi (x+1)*en b (x+1)*en b x := by
 unfold lo hi numerator en coeff0 coeff1 coeff2 coeff3 coeff4;grind

theorem multnz {x y:Rat} (h:x≠0) (g:y≠0) : x*y≠0 := by
 intro z;have h1:=Field.mul_inv_cancel h;have g1:=Field.mul_inv_cancel g
 have e: (x*y)*(x⁻¹*y⁻¹)=1:=by grind
 rw [z] at e;grind

theorem low_nz (m:Nat) : lo (m:Rat)≠0 := by
 cases m with
 | zero=>simp [lo] <;> grind
 | succ m=>have h:=OrderedRing.natCast_nonneg (R:=Rat) (a:=m)
           simp only [lo,Semiring.natCast_succ];grind
theorem high_nz (m:Nat) : hi (m:Rat)≠0 := wtNz _
theorem den_nz (m:Nat) : denom (m:Rat)≠0 := by
 intro z;have h:=multnz (by decide : (15015:Rat)≠0) (low_nz m)
 have g:=multnz (high_nz m) (high_nz m)
 have e:=multnz h g
 unfold denom at z;grind

theorem evaluated (n m:Nat) :
 lo (m:Rat)*hi (m:Rat)*link n m=en (((n:Rat)+1)^2) m := by
 cases m with
 | zero=>simp [link,en] <;> grind
 | succ m=>have r:=linknum n m
           simp only [wt,Semiring.natCast_succ] at r
           simp only [lo,hi,en,Semiring.natCast_succ];grind

theorem difference (n m:Nat) :
 integral (((n:Rat)+1)^2) ((m:Rat)+1)-integral (((n:Rat)+1)^2) m=
 2*(link n (m+1))^2+4*link n (m+1)*link n m := by
 let b:=((n:Rat)+1)^2;let x:Rat:=m;let l:=lo x;let h:=hi x;let t:=hi (x+1)
 let L:=link n m;let H:=link n (m+1)
 have p:denom x*integral b x=numerator b x:=divide _ _ (den_nz m)
 have dn:denom (x+1)≠0:=by simpa only [x,Semiring.natCast_succ] using den_nz (m+1)
 have q:denom (x+1)*integral b (x+1)=numerator b (x+1):=divide _ _ dn
 have et:lo (x+1)=h:=by dsimp [lo,h,hi];grind
 have d:denom x=15015*l*h^2:=rfl
 have z:denom (x+1)=15015*h*t^2:=by unfold denom;rw [et]
 have g:t≠0:=by simpa only [x,t,Semiring.natCast_succ] using high_nz (m+1)
 have ne:=multnz (den_nz m) (multnz g g)
 have e0:l*h*L=en b x:=evaluated n m
 have e1:h*t*H=en b (x+1) := by
   have v:=evaluated n (m+1);simp only [Semiring.natCast_succ] at v
   change lo (x+1)*t*H=en b (x+1) at v
   rw [et] at v;exact v
 have r:=rational_certificate b x
 change l*h*numerator b (x+1)-t^2*numerator b x=30030*l*(en b (x+1))^2+60060*t*en b (x+1)*en b x at r
 rw [←q,←p,←e0,←e1,d,z] at r
 change integral b (x+1)-integral b x=2*H^2+4*H*L
 apply cancel _ _ (denom x*(t*t)) ne
 rw [d];grind
#print axioms rational_certificate
#print axioms difference
end LQG.Geometry.FourthReturnPrimitive
