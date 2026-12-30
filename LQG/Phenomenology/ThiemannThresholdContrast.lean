import LQG.Phenomenology.ThiemannVisibilityOptimum

/-! # Nonuniformity of threshold scattering across actual TR extensions
Use the two momentum windows t=tanh(πk/2) ∈ [a,5a/4] and
[15a/4,4a], with equal incoming probability and cot β=2a.
For any a∈(0,1/4) these windows have strictly positive physical dk
length and fit into a band shrinking to zero momentum as a→0.
The theorem applies to *any* spectrally normalized subpacket on each
window, not formal endpoint masses or a sample of test frequencies. -/
namespace LQG.Phenomenology.TRVisibility
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem re_times_den (u:R){t:R}(T:0<t):
    phR u t*d u t=u*u-t*t:=by
  have J:=Field.mul_inv_cancel (Preorder.ne_of_gt (d_pos u T))
  simp only [phR,Field.div_eq_mul_inv];grind

theorem low_bin_witness {a t:R}(A:0<a)(L:a≤t)(U:4*t≤5*a):
    39≤89*phR (2*a) t:=by
  have T:=Preorder.lt_of_lt_of_le A L
  have J:=OrderedRing.mul_nonneg (show 0≤5*a-4*t by grind) (show 0≤5*a+4*t by grind)
  have E:=re_times_den (2*a) T
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (d_pos (2*a) T)).mp
  calc 39*d (2*a) t ≤ 89*((2*a)*(2*a)-t*t):=by unfold d;grind
       _=89*phR (2*a) t*d (2*a) t:=by rw [←E];grind

theorem high_bin_witness {a t:R}(A:0<a)(T:0<t)(L:15*a≤4*t):
    161≤-289*phR (2*a) t:=by
  have J:=OrderedRing.mul_nonneg (show 0≤4*t-15*a by grind) (show 0≤4*t+15*a by grind)
  have E:=re_times_den (2*a) T
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (d_pos (2*a) T)).mp
  calc 161*d (2*a) t ≤ -289*((2*a)*(2*a)-t*t):=by unfold d;grind
       _= -289*phR (2*a) t*d (2*a) t:=by rw [←E];grind

/-- Real and imaginary means of any distribution of unit phases form a
subunit vector. Derivation is from the pointwise squared deviation from
its *own* mean, not an assumption on the visibility observable. -/
theorem subunit_mean {X:Type}(M:State X R)(x y:X→R)
    (hx:M.admissible x)(hy:M.admissible y)(U:∀k,x k*x k+y k*y k=1):
    M.avg x*M.avg x+M.avg y*M.avg y≤1:=by
  let X':=M.avg x;let Y':=M.avg y
  have H:∀k, -(1+X'*X'+Y'*Y')≤(-2*X')*x k+(-2*Y')*y k:=by
    intro k
    have W:=sq_nn (x k-X');have Z:=sq_nn (y k-Y');have Q:=U k;grind
  have Z:=M.lower (M.linearDom hx hy (-2*X') (-2*Y')) H
  rw [M.linear hx hy] at Z
  dsimp only [X',Y'] at *;grind

/-- Half the probability on each window. The physical output ray has
overlap equal to the complex average ((x+X)+i(y+Y))/2 because the
supports are disjoint and reflection is diagonal in k. The conclusion
means 1−|⟨f,Uf⟩|² ≥ (12800/25721)², independent of scale a. -/
theorem two_bin_loss {P Q:Type}(M:State P R)(N:State Q R){a:R}(A:0<a)
    (s:P→R)(t:Q→R)(lows:∀k,a≤s k ∧ 4*s k≤5*a)(highs:∀k,0<t k ∧ 15*a≤4*t k)
    (Us:M.admissible fun k=>phR (2*a) (s k))(Vs:M.admissible fun k=>phI (2*a) (s k))
    (Ut:N.admissible fun k=>phR (2*a) (t k))(Vt:N.admissible fun k=>phI (2*a) (t k)):
    let x:=M.avg fun k=>phR (2*a) (s k);let y:=M.avg fun k=>phI (2*a) (s k)
    let X:=N.avg fun k=>phR (2*a) (t k);let Y:=N.avg fun k=>phI (2*a) (t k)
    (25600:R)*25600≤25721*25721*(4-(x+X)*(x+X)-(y+Y)*(y+Y)):=by
  let x:=M.avg fun k=>phR (2*a) (s k);let y:=M.avg fun k=>phI (2*a) (s k)
  let X:=N.avg fun k=>phR (2*a) (t k);let Y:=N.avg fun k=>phI (2*a) (t k)
  have S:=subunit_mean M _ _ Us Vs (fun k=>endpoints_are_unit (2*a) (Preorder.lt_of_lt_of_le A (lows k).1))
  have T:=subunit_mean N _ _ Ut Vt (fun k=>endpoints_are_unit (2*a) (highs k).1)
  change x*x+y*y≤1 at S;change X*X+Y*Y≤1 at T
  have J:=M.lower (M.linearDom Us Vs 89 0) (fun k=>show 39≤_ by
    have H:=low_bin_witness A (lows k).1 (lows k).2;grind)
  have K:=N.lower (N.linearDom Ut Vt (-289) 0) (fun k=>show 161≤_ by
    have H:=high_bin_witness A (highs k).1 (highs k).2;grind)
  rw [M.linear Us Vs] at J;rw [N.linear Ut Vt] at K
  change 39≤89*x+0*y at J;change 161≤(-289)*X+0*Y at K
  have score:25600≤25721*(x-X):=by grind
  have mult:=OrderedRing.mul_nonneg (show 0≤25721*(x-X)-25600 by grind)
    (show 0≤25721*(x-X)+25600 by grind)
  have other:=sq_nn (y-Y)
  change (25600:R)*25600≤25721*25721*(4-(x+X)*(x+X)-(y+Y)*(y+Y))
  grind

end LQG.Phenomenology.TRVisibility
#print axioms LQG.Phenomenology.TRVisibility.two_bin_loss
