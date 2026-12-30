import LQG.Phenomenology.ThiemannBandVisibility

/-! # Which TR extension maximizes loss of return to an incident ray?
The endpoint midpoint of the relative phases saturates the universal chord
bound exactly at u²=ab. In the continuum, endpoints themselves are not
normalizable states; midpoint concentration describes a supremum. -/
namespace LQG.Phenomenology.TRVisibility
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def midR(u a b:R):R:=(phR u a+phR u b)/2
def midI(u a b:R):R:=(phI u a+phI u b)/2

theorem endpoints_are_unit (u:R){t:R}(T:0<t):
    phR u t*phR u t+phI u t*phI u t=1:=by
  have J:=Field.mul_inv_cancel (Preorder.ne_of_gt (d_pos u T))
  simp only [phR,phI,Field.div_eq_mul_inv]
  unfold d at *;grind

theorem mid_components (u:R){a b:R}(A:0<a)(B:0<b):
    midR u a b*(d u a*d u b)=base u a b*hx u a b ∧
    midI u a b*(d u a*d u b)=base u a b*hy u a b:=by
  have J:=Field.mul_inv_cancel (Preorder.ne_of_gt (d_pos u A))
  have K:=Field.mul_inv_cancel (Preorder.ne_of_gt (d_pos u B))
  have two : (2:R)≠0 :=by have H:=OrderedRing.zero_lt_one (R:=R);grind
  have h2:=Field.mul_inv_cancel two
  unfold midR midI phR phI hx hy base d at *
  simp only [Field.div_eq_mul_inv]
  constructor <;> grind

theorem mid_loss (u:R){a b:R}(A:0<a)(B:0<b):
    (1-(midR u a b*midR u a b+midI u a b*midI u a b))*(d u a*d u b)=u*u*(b-a)*(b-a):=by
  have ⟨H,J⟩:=mid_components u A B
  let x:=midR u a b;let y:=midI u a b;let Z:=d u a*d u b
  let C:=base u a b;let V:=hx u a b;let W:=hy u a b
  change x*Z=C*V at H;change y*Z=C*W at J
  have N:V*V+W*W=Z:=axis_sq ..
  have P:0<Z:=OrderedRing.mul_pos (d_pos _ A) (d_pos _ B)
  have T:(x*x+y*y)*Z*Z=C*C*Z:=calc
    _=(x*Z)*(x*Z)+(y*Z)*(y*Z):=by grind
    _=(C*V)*(C*V)+(C*W)*(C*W):=by rw [H,J]
    _=C*C*(V*V+W*W):=by grind
    _=C*C*Z:=by rw [N]
  have I:=Field.mul_inv_cancel (Preorder.ne_of_gt P)
  have E:(x*x+y*y)*Z=C*C:=by grind
  change (1-(x*x+y*y))*Z=_
  have F:Z-C*C=u*u*(b-a)*(b-a):=by dsimp [Z,C,d,base];grind
  grind

theorem optimal_return_loss {u a b:R}(A:0<a)(B:0<b)(angle:u*u=a*b):
    (1-(midR u a b*midR u a b+midI u a b*midI u a b))*(a+b)*(a+b)=(b-a)*(b-a):=by
  let m:=1-(midR u a b*midR u a b+midI u a b*midI u a b)
  have J:=mid_loss u A B
  change m*(d u a*d u b)=u*u*(b-a)*(b-a) at J
  have D:d u a*d u b=(a*b)*((a+b)*(a+b)):=by unfold d;rw [angle];grind
  rw [D,angle] at J
  have C:=Field.mul_inv_cancel (Preorder.ne_of_gt (OrderedRing.mul_pos A B))
  change m*(a+b)*(a+b)=_;grind

/-- In the whole half-line band [K,∞), the range of tanh(πk/2) is
[a,1), a=(1−q)/(1+q), q=exp(−πK). The best band loss is q², four
times smaller than the earlier 4q² coarse vector-distance bound. -/
theorem high_pass_factor {q:R}(Q:0≤q):
    let a:=(1-q)/(1+q)
    (1-a)*(1-a)=q*q*((1+a)*(1+a)):=by
  have I:0<1+q:=by have H:=OrderedRing.zero_lt_one (R:=R);grind
  have J:=Field.mul_inv_cancel (Preorder.ne_of_gt I)
  simp only [Field.div_eq_mul_inv];grind

end LQG.Phenomenology.TRVisibility
#print axioms LQG.Phenomenology.TRVisibility.optimal_return_loss
#print axioms LQG.Phenomenology.TRVisibility.high_pass_factor
