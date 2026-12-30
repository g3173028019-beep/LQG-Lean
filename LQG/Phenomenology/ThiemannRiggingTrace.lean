import LQG.Phenomenology.ThiemannRiggingPartitions

/-! # Uniform error for the true quadratic shell density
H(v,y) is the pulled-back real/imaginary test-pair on 0≤v≤B, |y|≤v,
with v=p+ω and y=p−ω.  On the signed shell C=z it must be evaluated at
y=z/v; the Jacobian is 1/(2v). We bound *arbitrary* two-part Riemann
partitions, not a particular sampled trajectory, numerical model or a
postulated spectral-error estimate. -/
namespace LQG.Phenomenology.TRShellCore
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure RegularTrace (H:R→R→R)(B ly lv:R):Prop where
  transverse:∀ v y w,0≤v→v≤B→0≤w→w≤v→ -w≤y→y≤w→
    -(ly*w)≤H v y-H v 0 ∧ H v y-H v 0≤ly*w
  radial:∀v,0≤v→v≤B→-(lv*v)≤H v 0-H 0 0 ∧ H v 0-H 0 0≤lv*v

private theorem div_nn {x y:R}(X:0≤x)(Y:0<y):0≤x/y:=by
  rw [Field.div_eq_mul_inv];exact OrderedRing.mul_nonneg X (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr Y))

theorem triangle_slice {r z v:R}(P:0<r)(V:r≤v)(Zl:-(r*r)≤z)(Zu:z≤r*r):
    0≤(r*r)/v ∧ (r*r)/v≤v ∧ -((r*r)/v)≤z/v ∧ z/v≤(r*r)/v:=by
  have T:=Preorder.lt_of_lt_of_le P V;have w:=Preorder.ne_of_gt T
  have S:=OrderedRing.mul_nonneg (show 0≤v-r by grind) (show 0≤v+r by grind)
  refine ⟨div_nn (le_of_lt (OrderedRing.mul_pos P P)) T,?_,?_,?_⟩
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right T).mp
    rw [Field.div_mul_cancel w];grind
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right T).mp
    rw [Ring.neg_mul,Field.div_mul_cancel w,Field.div_mul_cancel w];exact Zl
  · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right T).mp
    rwa [Field.div_mul_cancel w,Field.div_mul_cancel w]

def shellRemainder (H:R→R→R)(z v:R):R:=(H v (z/v)-H v 0)/v
def radialRemainder (H:R→R→R)(v:R):R:=(H v 0-H 0 0)/v

private theorem high_sum {r z B ly lv:R}(H:R→R→R)(p:Partition R r B)
    (Rr:0<r)(Y:0≤ly)(Q:RegularTrace H B ly lv)(Zl:-(r*r)≤z)(Zu:z≤r*r):
    -(ly*r)≤rightSum p (shellRemainder H z) ∧ rightSum p (shellRemainder H z)≤ly*r:=by
  let c:=ly*(r*r)
  let E:=fun v:R=>c*(1/v)
  have C:0≤c:=OrderedRing.mul_nonneg Y (le_of_lt (OrderedRing.mul_pos Rr Rr))
  have cells:∀x y,r≤x→x<y→y≤B→ -(E x-E y)≤(y-x)*shellRemainder H z y ∧
      (y-x)*shellRemainder H z y≤E x-E y:=by
    intro x y rx xy yB
    have X:=Preorder.lt_of_lt_of_le Rr rx;have Y':=Preorder.lt_trans X xy
    have ⟨w0,wv,zL,zU⟩:=triangle_slice Rr (le_trans rx (le_of_lt xy)) Zl Zu
    have M:=Q.transverse y (z/y) ((r*r)/y) (le_of_lt Y') yB w0 wv zL zU
    have G:=inverse_cell X (le_of_lt xy)
    have D:(y-x)/y*(ly*((r*r)/y))≤E x-E y:=calc
      _=c*((y-x)/(y*y)):=by dsimp only [c];simp only [Field.div_eq_mul_inv,Field.inv_mul];grind
      _≤c*(1/x-1/y):=OrderedRing.mul_le_mul_of_nonneg_left G C
      _=_:=by dsimp only [E];grind
    have N:=OrderedRing.mul_nonneg (div_nn (show 0≤y-x by grind) Y') (OrderedRing.mul_nonneg Y w0)
    exact interval_weight Y' (le_of_lt xy) (le_trans N D) M D
  have J:=sum_telescope p (le_refl r) (le_refl B) _ E cells
  have Er:E r=ly*r:=by
    have I:=Field.mul_inv_cancel (Preorder.ne_of_gt Rr)
    dsimp [c,E];simp only [Field.div_eq_mul_inv];grind
  have Eb:0≤E B:=OrderedRing.mul_nonneg C (div_nn (show (0:R)≤1 by
    exact le_of_lt OrderedRing.zero_lt_one) (Preorder.lt_of_lt_of_le Rr (ordered p)))
  rw [Er] at J;constructor <;> grind

private theorem low_sum {r B ly lv:R}(H:R→R→R)(p:Partition R 0 r)
    (rB:r≤B)(V:0≤lv)(Q:RegularTrace H B ly lv):
    -(lv*r)≤rightSum p (radialRemainder H) ∧ rightSum p (radialRemainder H)≤lv*r:=by
  let E:=fun v:R=> -(lv*v)
  have C:∀x y,(0:R)≤x→x<y→y≤r→ -(E x-E y)≤(y-x)*radialRemainder H y ∧
      (y-x)*radialRemainder H y≤E x-E y:=by
    intro x y x0 xy yr
    have P:=Preorder.lt_of_le_of_lt x0 xy
    have eq:(y-x)/y*(lv*y)=E x-E y:=by
      have I:=Field.mul_inv_cancel (Preorder.ne_of_gt P);dsimp only [E];simp only [Field.div_eq_mul_inv];grind
    have N:=OrderedRing.mul_nonneg V (show 0≤y-x by grind)
    apply interval_weight P (le_of_lt xy) (by dsimp [E];grind) (Q.radial y (le_of_lt P) (le_trans yr rB))
    exact le_of_eq eq
  have J:=sum_telescope p (le_refl 0) (le_refl r) _ E C
  dsimp only [E] at J;constructor <;> grind

/-- After removal of H₀ log(B²/|z|)/4 and its integrable finite part,
the remaining spectral density is bounded by (ly+lv)√|z|/2.
This kernel theorem proves the underlying signed twice-density estimate
on all right Riemann sums; only the ordinary passage to the Lebesgue
integrals and the elementary integral of 1/v are external to this leaf. -/
theorem arbitrary_mesh_trace_error {r z B ly lv:R}(H:R→R→R)
    (lo:Partition R 0 r)(hi:Partition R r B)(Rr:0<r)(Y:0≤ly)(V:0≤lv)
    (Q:RegularTrace H B ly lv)(Zl:-(r*r)≤z)(Zu:z≤r*r):
    let e:=rightSum hi (shellRemainder H z)-rightSum lo (radialRemainder H);
    -((ly+lv)*r)≤e ∧ e≤(ly+lv)*r:=by
  have h:=high_sum H hi Rr Y Q Zl Zu
  have l:=low_sum H lo (ordered hi) V Q
  dsimp only;constructor <;> grind

end LQG.Phenomenology.TRShellCore
#print axioms LQG.Phenomenology.TRShellCore.arbitrary_mesh_trace_error
