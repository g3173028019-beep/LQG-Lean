import LQG.Canonical.ChangingSpinBulkOffCenter
/-! The actual directed raising weight in high-spin units tends to 1/2,
which the sum rule alone cannot establish. Before taking a limit the two
edge weights are DIFFERENT. Their raising fraction is exactly
j/(2j+1), including its first asymmetric correction. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP SpinForm ConePencil
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
theorem rational_split(s:Nat)(hs:2≤s):
    (ShellRates.rate s true)*((s:Rat)+1)*2=(cas s)*(s:Rat):=by
  let q:Rat:=(s:Rat)
  have pos:0≤q:=Rat.natCast_nonneg
  have e:(ShellRates.rate s true)*(8*(q+1))=q*(q+2)*q:=by
    unfold ShellRates.rate ShellRates.N ShellRates.D
    simp only [ite_eq_right (show ¬s<2 by omega),ite_true,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
    apply Rat.div_mul_cancel;dsimp only [q] at *;grind
  have c:cas s*4=q*(q+2):=Rat.div_mul_cancel (by decide)
  have cp:=congrArg (fun a:Rat=>a*q) c
  change ShellRates.rate s true*(q+1)*2=cas s*q;grind
theorem split_scaled {J:RatLift R}(Q:Roots J)(T u:Nat)(h:1≤u):
    ((u:R)+2)*(2*wtScaled Q T u true-casScaled Q T u^2)= -(casScaled Q T u)^2:=by
  let q:=cas (u+1)
  have e:=congrArg J.f (rational_split (u+1) (by omega))
  simp only [J.times,J.plus,J.one] at e
  have l:J.f (2:Rat)=(2:R):=by rw [show (2:Rat)=1+1 by decide +kernel,J.plus,J.one];grind
  rw [J_nat,Semiring.natCast_succ,l] at e
  have a:=Q.square (ShellRates.rate (u+1) true) (Rat.le_of_lt (ShellRates.all_positive _ _))
  have b:=Q.square q (cas_nneg _)
  have p:=congrArg (fun z:R=>(scale T)^2*z) e
  have b2:=congrArg (fun z:R=>(scale T)^2*((u:R)+1)*z) b
  dsimp only [q] at b b2
  rw [←a,←b] at p
  simp only [wtScaled,casScaled,onSite,signed,ite_true]
  grind

theorem global_out {J:RatLift R}(Q:Roots J)(T u:Nat)(h:u≤T):
    0≤wtScaled Q T u true ∧ wtScaled Q T u true≤4:=by
  have p:=coefficients Q
  have nn:=Q.nonneg (cas (u+1)) (cas_nneg _)
  have bound:=bound_pot Q u
  have θ:=J_mono J _ _ (Rat.natCast_le_natCast.mpr h);rw [J_nat,J_nat] at θ
  have tnn:0≤(T:R):=OrderedRing.natCast_nonneg
  have tp:0<(T:R)+1:=by grind
  have iv:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr tp)
  have max':=OrderedRing.mul_le_mul_of_nonneg_right (show 2*onSite Q u≤2*((T:R)+1) by grind) iv
  have one:=Field.mul_inv_cancel (Preorder.ne_of_gt tp)
  let c:=scale (R:=R) T
  have c0:0≤c:=by dsimp only [c,scale];grind
  have v0:0≤onSite Q u:=nn
  have s0:0≤c*onSite Q u:=OrderedRing.mul_nonneg c0 v0
  have sb:c*onSite Q u≤2:=by dsimp only [c,scale];grind
  have y:=OrderedRing.mul_le_mul_of_nonneg_left (p.2.2.1 u) c0
  have yn:=OrderedRing.mul_nonneg c0 (Preorder.le_of_lt (p.1 u))
  have m:=OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans y sb) yn
  have q:=congrArg (fun z:R=>c^2*z) (p.2.1 u)
  have pn:0≤c^2*(signed Q u true)^2:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  have dn:0≤c^2*(signed Q u false)^2:=OrderedRing.mul_nonneg OrderedRing.sq_nonneg OrderedRing.sq_nonneg
  change 0≤c^2*(signed Q u true)^2 ∧ c^2*(signed Q u true)^2≤4
  exact ⟨pn,by grind⟩

theorem near_edge {J:RatLift R}(Q:Roots J)(k T u:Nat)(high:k+1≤T)(lo:T≤u+k)(hi:u≤T+k):
    let e:=variation (R:=R) k T;let w:=wtScaled Q T u true;
    -7*e≤2*w-1 ∧ 2*w-1≤7*e:=by
  let d:=casScaled Q T u;let e:=variation (R:=R) k T;let w:=wtScaled Q T u true
  have exact':((u:R)+2)*(2*w-d^2)= -d^2:=split_scaled Q T u (by omega)
  obtain ⟨_,_,_,_,l,h,c⟩:=near_site Q k T u high lo hi
  change -3*e≤d^2-1 at l;change d^2-1≤3*e at h;change d^2≤4 at c
  have un:0≤(u:R):=OrderedRing.natCast_nonneg
  have kn:0≤(k:R):=OrderedRing.natCast_nonneg
  have tn:0≤(T:R):=OrderedRing.natCast_nonneg
  have n:=J_mono J _ _ (Rat.natCast_le_natCast.mpr lo)
  rw [J_nat,J_nat,Semiring.natCast_add] at n
  have non:=OrderedRing.mul_nonneg un kn
  have ip:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (show 0<(T:R)+1 by grind))
  have lb:=OrderedRing.mul_le_mul_of_nonneg_right (show (T:R)+1≤((u:R)+2)*((k:R)+1) by grind) ip
  have one:=Field.mul_inv_cancel (show (T:R)+1≠0 by grind)
  have wide:1≤((u:R)+2)*e:=by dsimp only [e,variation];grind
  have sd:0≤d^2:=OrderedRing.sq_nonneg
  have ep:0≤e:=(variation_size Q k T high).1
  have lo': -4*e≤2*w-d^2:=by
    apply Classical.byContradiction;intro no
    have gh:2*w-d^2< -4*e:=by grind
    have bad:=OrderedRing.mul_lt_mul_of_pos_left gh (show 0<(u:R)+2 by grind)
    grind
  have hi':2*w-d^2≤0:=by
    apply Classical.byContradiction;intro no
    have bad:=OrderedRing.mul_pos (show 0<(u:R)+2 by grind) (show 0<2*w-d^2 by grind)
    grind
  change -7*e≤2*w-1 ∧ 2*w-1≤7*e;constructor <;>grind
#print axioms split_scaled
#print axioms near_edge
end LQG.Canonical.BulkSpin
