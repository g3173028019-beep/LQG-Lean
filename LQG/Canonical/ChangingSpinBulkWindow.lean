import LQG.Canonical.ChangingSpinBulkContraction
/-! Frozen Casimir window at high spin. For a forward neighborhood of
radius k about twice-spin T+1≥k+2, rescaling H by the initial j gives
a normalized Casimir that differs from one by at most (k+1)/(T+1).
For the two weighted daughter rates the SUM (not an assumed equal split)
is exactly its square everywhere in the window. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP SpinForm ConePencil
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
attribute [local instance] Semiring.natCast
def scale(T:Nat):R:=2*((T:R)+1)⁻¹
def variation(k T:Nat):R:=((k:R)+1)*((T:R)+1)⁻¹
def casScaled {J:RatLift R}(Q:Roots J)(T t:Nat):R:=scale T*onSite Q t
def wtScaled {J:RatLift R}(Q:Roots J)(T t:Nat)(b:Bool):R:=(scale T)^2*(signed Q t b)^2

theorem bound_pot {J:RatLift R}(Q:Roots J)(u:Nat):
    (u:R)+1≤2*onSite Q u ∧ 2*onSite Q u≤(u:R)+2:=by
  have b:=on_bounds Q (u+1)
  have lift_half (q:Rat):2*J.f (q/2)=J.f q:=by
    have e:=J.plus (q/2) (q/2);rw [show q/2+q/2=q by grind] at e;grind
  have l:=lift_half (((u+1:Nat):Rat))
  have h:=lift_half (((u+1:Nat):Rat)+1)
  rw [J.plus,J.one] at h
  rw [J_nat J (u+1),Semiring.natCast_succ] at h l
  change _≤onSite Q u ∧ onSite Q u≤_ at b
  constructor <;>grind

private theorem lift_le(J:RatLift R)(u v:Nat)(h:u≤v):(u:R)≤(v:R):=by
  have e:=J_mono J _ _ (Rat.natCast_le_natCast.mpr h)
  rwa [J_nat,J_nat] at e
theorem variation_size {J:RatLift R}(Q:Roots J)(k T:Nat)(h:k+1≤T):
    0≤variation (R:=R) k T ∧ variation (R:=R) k T≤1:=by
  have p:0≤(T:R):=OrderedRing.natCast_nonneg
  have v:0≤(k:R):=OrderedRing.natCast_nonneg
  have positive:0<(T:R)+1:=by grind
  have ip:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr positive)
  have l:=lift_le J k T (by omega)
  have s:=OrderedRing.mul_le_mul_of_nonneg_right (show (k:R)+1≤(T:R)+1 by grind) ip
  have unit:=Field.mul_inv_cancel (Preorder.ne_of_gt positive)
  exact ⟨OrderedRing.mul_nonneg (by grind) ip,by dsimp only [variation];grind⟩

theorem actual_window {J:RatLift R}(Q:Roots J)(k T:Nat)(h:k+1≤T)(p:V k):
    let u:=tip nextT T p;let d:=casScaled Q T u;let e:=variation (R:=R) k T
    0≤d ∧ 1-e≤d ∧ d≤1+e ∧
    wtScaled Q T u true+wtScaled Q T u false=d^2 ∧
    -3*e≤d^2-1 ∧ d^2-1≤3*e ∧ d^2≤4:=by
  let u:=tip nextT T p;let b:=((T:R)+1)⁻¹;let d:=casScaled Q T u;let e:=variation (R:=R) k T
  have step:=spin_drift k T h p
  change T≤u+k ∧ u≤T+k ∧ 1≤u at step
  have low:=lift_le J T (u+k) step.1;have top:=lift_le J u (T+k) step.2.1
  rw [Semiring.natCast_add] at low top
  have bnd:=bound_pot Q u
  have zz:0≤(T:R):=OrderedRing.natCast_nonneg
  have bb:0<(T:R)+1:=by grind
  have ip:0≤b:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr bb)
  have can:((T:R)+1)*b=1:=Field.mul_inv_cancel (Preorder.ne_of_gt bb)
  have l:=OrderedRing.mul_le_mul_of_nonneg_right
    (show (T:R)+1-((k:R)+1)≤2*onSite Q u by grind) ip
  have r:=OrderedRing.mul_le_mul_of_nonneg_right
    (show 2*onSite Q u≤(T:R)+1+((k:R)+1) by grind) ip
  have de:1-e≤d ∧ d≤1+e:=by dsimp only [d,e,casScaled,variation,scale,b] at *;constructor <;>grind
  have en:=variation_size Q k T h
  change 0≤e ∧ e≤1 at en
  have dp:0≤d:=by grind
  have dp2:d≤2:=by grind
  have v:=coefficients Q
  have sum:wtScaled Q T u true+wtScaled Q T u false=d^2:=by
    have nn:=congrArg (fun a:R=>(scale T)^2*a) (v.2.1 u)
    rw [v.2.2.2.2 u step.2.2] at nn
    dsimp only [d,wtScaled,casScaled];grind
  have m:=OrderedRing.mul_le_mul_of_nonneg_right (show -e≤d-1 by grind) (show 0≤d+1 by grind)
  have n:=OrderedRing.mul_le_mul_of_nonneg_right (show d-1≤e by grind) (show 0≤d+1 by grind)
  have q:=OrderedRing.mul_le_mul_of_nonneg_left (show d+1≤3 by grind) en.1
  have cq:=OrderedRing.mul_le_mul_of_nonneg_right dp2 dp
  change 0≤d ∧ 1-e≤d ∧ d≤1+e ∧ _=d^2 ∧ -3*e≤d^2-1 ∧ d^2-1≤3*e ∧ d^2≤4
  exact ⟨dp,de.1,de.2,sum,by grind,by grind,by grind⟩
#print axioms bound_pot
#print axioms actual_window
end LQG.Canonical.BulkSpin
