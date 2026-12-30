import LQG.Phenomenology.DecemberFourierIdentity

/-!
# Exact direction-independent bounds on trace-free shear vectors
Instead of choosing an anisotropy-angle sextant, we optimize the linear
forms over their finite sign cube and use the transverse Gram determinant.
No floating point sampling or assumed directional bound occurs.
-/
namespace LQG.Phenomenology.December2026

noncomputable section

private def s (e : Bool) : ℤ := if e then 1 else -1
private def av (x : ℝ) : Bool := decide (0 ≤ x)

private theorem sign_abs (x : ℝ) : |x| = (s (av x) : ℝ)*x := by
  by_cases hx : 0 ≤ x
  · simp [av,s,hx,abs_of_nonneg hx]
  · simp [av,s,hx,abs_of_neg (lt_of_not_ge hx)]

private def width (u v w : ℤ) := 3*(u^2+v^2+w^2)-(u+v+w)^2
private theorem three_sign_width (a b c : Bool) : width (s a) (s b) (s c) ≤ 8 := by
  cases a <;> cases b <;> cases c <;> decide

private def ca (a b c e : Bool) : ℤ := 2*s a+2*s b-s c-s e
private def cb (a c d f : Bool) : ℤ := -s a+2*s c+2*s d-s f
private def cc (b d e f : Bool) : ℤ := -s b-s d+2*s e+2*s f
private theorem six_sign_width (a b c d e f : Bool) :
    width (ca a b c e) (cb a c d f) (cc b d e f) ≤ 216 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem projected_cauchy (u v w a b d : ℝ) (ht : a+b+d=0) :
    3*(u*a+v*b+w*d)^2 ≤
    (3*(u^2+v^2+w^2)-(u+v+w)^2)*(a^2+b^2+d^2) := by
  have hd : d= -a-b := by linarith
  subst d
  nlinarith [sq_nonneg ((v-w)*a+(w-u)*b+(u-v)*(-a-b))]

theorem transverse_lone_squared (a b d : ℝ) (ht : a+b+d=0) :
    3*(|a|+|b|+|d|)^2 ≤ 8*(a^2+b^2+d^2) := by
  let u : ℝ := s (av a)
  let v : ℝ := s (av b)
  let w : ℝ := s (av d)
  have h : 3*(u^2+v^2+w^2)-(u+v+w)^2≤8 := by
    dsimp only [u,v,w]
    have h := three_sign_width (av a) (av b) (av d)
    unfold width at h
    exact_mod_cast h
  rw [sign_abs a,sign_abs b,sign_abs d]
  exact (projected_cauchy u v w a b d ht).trans
    (mul_le_mul_of_nonneg_right h (by positivity))

def sixAbs (a b d : ℝ) : ℝ :=
  |2*a-b|+|2*a-d|+|2*b-a|+|2*b-d|+|2*d-a|+|2*d-b|

theorem transverse_six_squared (a b d : ℝ) (ht : a+b+d=0) :
    (sixAbs a b d)^2 ≤ 72*(a^2+b^2+d^2) := by
  let e1 := av (2*a-b); let e2 := av (2*a-d)
  let e3 := av (2*b-a); let e4 := av (2*b-d)
  let e5 := av (2*d-a); let e6 := av (2*d-b)
  let u : ℝ := ca e1 e2 e3 e5
  let v : ℝ := cb e1 e3 e4 e6
  let w : ℝ := cc e2 e4 e5 e6
  have h : 3*(u^2+v^2+w^2)-(u+v+w)^2 ≤ 216 := by
    dsimp only [u,v,w]
    have h := six_sign_width e1 e2 e3 e4 e5 e6
    unfold width at h
    exact_mod_cast h
  have he : sixAbs a b d=u*a+v*b+w*d := by
    unfold sixAbs
    rw [sign_abs (2*a-b),sign_abs (2*a-d),sign_abs (2*b-a),sign_abs (2*b-d),
      sign_abs (2*d-a),sign_abs (2*d-b)]
    dsimp [u,v,w,ca,cb,cc,e1,e2,e3,e4,e5,e6]
    push_cast
    ring
  have hl := (projected_cauchy u v w a b d ht).trans
    (mul_le_mul_of_nonneg_right h (by positivity))
  rw [he]
  linarith

/-- Upper bounds used for the large-anisotropy regime, stated for an
arbitrary non-normalized radial direction of length χ. -/
theorem angular_bounds (a b d χ : ℝ) (ht : a+b+d=0) (hn : a^2+b^2+d^2=χ^2)
    (hχ : 0 ≤ χ) :
    |a|+|b|+|d| ≤ (49/30:ℝ)*χ ∧ sixAbs a b d ≤ (297/35:ℝ)*χ := by
  have h3 := transverse_lone_squared a b d ht
  have h6 := transverse_six_squared a b d ht
  rw [hn] at h3 h6
  constructor
  · by_contra h
    have h' := lt_of_not_ge h
    nlinarith [mul_pos (sub_pos.mpr h') (show 0< |a|+|b|+|d|+49/30*χ by linarith [abs_nonneg a,abs_nonneg b,abs_nonneg d])]
  · by_contra h
    have h' := lt_of_not_ge h
    have hx : 0 ≤ sixAbs a b d := by unfold sixAbs; positivity
    nlinarith [mul_pos (sub_pos.mpr h') (show 0<sixAbs a b d+297/35*χ by linarith)]

/-- First-derivative upper envelope for the 30 rotating signed modes. -/
def linearEnvelope (k c a b d : ℝ) : ℝ :=
  k/8*cyc (fun x y _ => |2*x+2*y|) a b d +
  3*k/8*cyc (fun x y z => |2*x+y+z|) a b d +
  k/8*symSix (fun x y z => |2*x+y-z|) a b d +
  (k/4-c/2)*cyc (fun x y _ => |x+y|) a b d

theorem linearEnvelope_reduce (k c a b d : ℝ) (ht : a+b+d=0) :
    linearEnvelope k c a b d =
       (7*k/8-c/2)*(|a|+|b|+|d|) + k/8*sixAbs a b d := by
  have hp (a b d : ℝ) (h : a+b+d=0) :
      2*a+2*b= -(2*d) ∧ 2*a+b+d=a ∧ a+b= -d ∧ 2*a+b-d= -(2*d-a) := by
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have r1 := hp a b d ht
  have r2 := hp b d a (by linarith)
  have r3 := hp d a b (by linarith)
  have r4 := hp a d b (by linarith)
  have r5 := hp d b a (by linarith)
  have r6 := hp b a d (by linarith)
  unfold linearEnvelope cyc symSix cyc sixAbs
  simp only [r1.1,r2.1,r3.1,r1.2.1,r2.2.1,r3.2.1,r1.2.2.1,r2.2.2.1,r3.2.2.1,
    r1.2.2.2,r2.2.2.2,r3.2.2.2,r4.2.2.2,r5.2.2.2,r6.2.2.2,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  ring

end
end LQG.Phenomenology.December2026

#print axioms LQG.Phenomenology.December2026.angular_bounds
