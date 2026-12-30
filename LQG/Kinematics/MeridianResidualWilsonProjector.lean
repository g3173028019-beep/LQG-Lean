import LQG.Kinematics.AnalyticMeridianSymmetries
/-! Exact finite symmetry reduction of a Wilson state on the two orthogonal
great circles. The branch flips are genuine ambient maps, so the residual
sum is not an invented sum over arbitrary edge permutations. One oriented
four-link fundamental trace is projected to ONE HALF of the product of
both complete circle characters. This result includes orientation-reversing
ambient maps, as in the all-analytic-diffeomorphism convention. -/
namespace LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
universe u
open ClosedCarrier ClosedCarrier.Laws
variable {R:Type u} [Lean.Grind.CommRing R]
abbrev Bank (R:Type u) [Lean.Grind.CommRing R]:=Arm→Spin R
def oriented (rev:Bool) (x:Spin R):Spin R:=if rev then x⁻¹ else x
def pull (s:Symmetry) (A:Bank R) (i:Arm):Spin R:=oriented s.ends (A (onArm s i))
def loop (A:Bank R) (c:Bool):Spin R:=A (c,false)*(A (c,true))⁻¹
def character (A:Bank R) (c:Bool):R:=(loop A c).val.tr
def productState (A:Bank R):R:=character A false*character A true
def connectedState (A:Bank R):R:=(loop A false*loop A true).val.tr

theorem reverse_trace (x:Spin R):x⁻¹.val.tr=x.val.tr:=rfl
private theorem link_comm (a b:Spin R):(a*b⁻¹).val.tr=(b*a⁻¹).val.tr:=by
  have h:=reverse_trace (a*b⁻¹)
  rw [inv_mul,inv_inv] at h;exact h.symm
private theorem link_parity (a b:Spin R) (k:Bool):
    (oriented k a*(oriented k b)⁻¹).val.tr=(a*b⁻¹).val.tr:=by
  cases k with
  | false=>rfl
  | true=>
    change (a⁻¹*b⁻¹⁻¹).val.tr=_
    rw [inv_inv]
    have cyc:(a⁻¹*b).val.tr=(b*a⁻¹).val.tr:=Q.tr_cyclic ..
    exact cyc.trans (link_comm ..).symm
theorem circle_moves (s:Symmetry) (A:Bank R) (c:Bool):
    character (pull s A) c=character A (c.xor s.swap):=by
  unfold character loop pull;rw [link_parity];unfold onArm
  cases e:s.flip c <;> simp [e] <;> exact link_comm ..
theorem product_stable (s:Symmetry) (A:Bank R):productState (pull s A)=productState A:=by
  dsimp only [productState];rw [circle_moves,circle_moves]
  cases e:s.swap <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false] <;> grind

def branchFlip:Symmetry:=⟨false,Bool.not,false⟩
theorem flip_left (A:Bank R):loop (pull branchFlip A) false=(loop A false)⁻¹:=by
  unfold loop;rw [inv_mul,inv_inv];rfl
theorem fix_right (A:Bank R):loop (pull branchFlip A) true=loop A true:=rfl
theorem skein (p q:Spin R):(p*q).val.tr+(p⁻¹*q).val.tr=p.val.tr*q.val.tr:=by
  change (p.val.prod q.val).tr+(p.val.bar.prod q.val).tr=_
  dsimp [Q.tr,Q.prod,Q.bar,V.dot,V.neg];grind
theorem paired (A:Bank R):connectedState A+connectedState (pull branchFlip A)=productState A:=by
  dsimp only [connectedState];rw [flip_left,fix_right];exact skein ..
def make (swap sx sy ends:Bool):Symmetry:=⟨swap,fun i=>if i then sy else sx,ends⟩
theorem toggle (A:Bank R) (s y e:Bool):
    pull (make s true y e) A=pull branchFlip (pull (make s false y e) A):=by
  funext i;rcases i with ⟨axis,sign⟩
  cases axis <;> cases sign <;> cases s <;> cases e <;> cases y <;> rfl
def sumBool (f:Bool→R):R:=f false+f true
def residual (f:Bank R→R) (A:Bank R):R:=
  sumBool fun s=>sumBool fun y=>sumBool fun e=>sumBool fun x=>f (pull (make s x y e) A)
theorem exact_residual (A:Bank R):residual connectedState A=8*productState A:=by
  have pair (s y e:Bool):sumBool (fun x=>connectedState (pull (make s x y e) A))=productState A:=by
    change connectedState (pull (make s false y e) A)+connectedState (pull (make s true y e) A)=_
    rw [toggle,paired,product_stable]
  unfold residual;simp only [pair];unfold sumBool;grind
/-- The projected physical observable is characterized without dividing in
a formal coefficient ring. Over the reals, normalized average = productState/2. -/
theorem residual_twice (A:Bank R):2*residual connectedState A=16*productState A:=by rw [exact_residual];grind
#print axioms circle_moves
#print axioms paired
#print axioms exact_residual
end LQG.Kinematics.PetalOrientation.ArmReflection.Meridian
