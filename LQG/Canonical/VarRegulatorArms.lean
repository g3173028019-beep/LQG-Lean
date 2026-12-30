import LQG.Canonical.VarStraightStub

/-! Actual local outgoing edges of the electrically displaced regular
four-valent spin network, not only rays assigned to a vertex. The curves
are piecewise-polynomial Cʳ for any specified finite r. Before t=½ they
are exactly straight with the prescribed tilted outgoing tangent, so at
a fixed first regulator the second move has genuine straight arms to
work with. At t=1 they rejoin specified rays of the parent at the three
measured kink locations. -/
namespace LQG.Canonical.VarTetra.Arms
noncomputable section
open Matrix Filter Topology LQG.Geometry.FluxTetrahedron LQG.Canonical.VarTetra.Stub
open scoped ContDiff
def ax (e:ℝ):ℝ:=e*(1+e^2/3)
def tr (e:ℝ):ℝ:=e^3
def a (r:ℕ) (e t:ℝ):ℝ:=e*(1-bend r t)+ax e*(t-bend r t)
def b (r:ℕ) (e k t:ℝ):ℝ:=tr e*(t-bend r t)+k*bend r t
def curve (r:ℕ) (e k:ℝ) (i j:E) (t:ℝ):V:=a r e t •edge i+b r e k t •edge j
theorem regularity (r:ℕ) (e k:ℝ) (i j:E):ContDiff ℝ r (curve r e k i j):=by
  have c:=bent_smooth r
  unfold curve a b
  exact ((contDiff_const.mul (contDiff_const.sub c)).add (contDiff_const.mul (contDiff_id.sub c))).smul contDiff_const |>.add
    (((contDiff_const.mul (contDiff_id.sub c)).add (contDiff_const.mul c)).smul contDiff_const)
theorem ends (r:ℕ) (e k:ℝ) (i j:E):
    curve r e k i j 0=e •edge i ∧ curve r e k i j 1=k •edge j:=by
  simp [curve,a,b,straight (by norm_num: (0:ℝ)≤1/2),terminal]
theorem stub {i j:E} (ij:i≠j) (r:ℕ) (e k t:ℝ) (ht:t≤1/2):
    curve r e k i j t=e •edge i + (t*(e*coneScale e)) •child e i j:=by
  rw [child_formula,if_neg ij]
  funext x;simp [curve,a,b,straight ht,ax,tr]
  field_simp [(cone_pos e).ne'];ring
theorem coeff_indep {i j:E} (ij:i≠j) {A B C D:ℝ}
    (h:A •edge i + B •edge j=C •edge i+D •edge j):A=C ∧ B=D:=by
  have h₁:=congrArg (fun x:V=>x ⬝ᵥ edge i) h
  have h₂:=congrArg (fun x:V=>x ⬝ᵥ edge j) h
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,inner,if_neg ij,if_neg ij.symm,ite_true,eq_self] at h₁ h₂
  constructor <;> linarith
theorem no_self_cross {i j:E} (ij:i≠j) (r:ℕ) {e k:ℝ} (he:0<e) (hk:0<k):
    Function.Injective (curve r e k i j):=by
  intro t s h;obtain ⟨hA,hB⟩:=coeff_indep ij h
  have det:0<ax e*k+e*tr e:=by unfold ax tr;positivity
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (ax e*k+e*tr e)*(t-s)=0 by
    unfold a at hA;unfold b at hB;linear_combination (k-tr e)*hA+(e+ax e)*hB)).resolve_left det.ne'
theorem positive_transverse {r:ℕ} {e k t:ℝ} (he:0<e) (hk:0<k) (ht:0<t) (hT:t≤1):
    0<b r e k t:=by
  obtain ⟨h₁,h₂⟩:=bounds r ht.le hT
  unfold b
  rcases eq_or_lt_of_le h₁ with h|h
  · rw [←h];simp;unfold tr;positivity
  · have p:0≤tr e*(t-bend r t):=mul_nonneg (by unfold tr;positivity) (sub_nonneg.mpr h₂)
    exact add_pos_of_nonneg_of_pos p (mul_pos hk h)
theorem positive_axis {r:ℕ} {e t:ℝ} (he:0<e) (ht:0≤t) (hT:t<1):
    0<a r e t:=by
  obtain ⟨_,h₂⟩:=bounds r ht hT.le
  unfold a;apply add_pos_of_pos_of_nonneg (mul_pos he (sub_pos.mpr (h₂.trans_lt hT)))
  exact mul_nonneg (by unfold ax;positivity) (sub_nonneg.mpr h₂)
theorem no_first_axis {i j:E} (ij:i≠j) {r:ℕ} {e k t:ℝ} (he:0<e) (hk:0<k) (ht:0<t) (hT:t≤1) (s:ℝ):
    curve r e k i j t≠s •edge i:=by
  intro h;have hc:curve r e k i j t=s •edge i+(0:ℝ) •edge j:=by simpa using h
  exact (positive_transverse (r:=r) he hk ht hT).ne' (coeff_indep ij hc).2
theorem only_rejoins_at_end {i j:E} (ij:i≠j) {r:ℕ} {e k t:ℝ} (he:0<e) (ht:0≤t) (hT:t<1) (s:ℝ):
    curve r e k i j t≠s •edge j:=by
  intro h;have hc:curve r e k i j t=(0:ℝ) •edge i+s •edge j:=by simpa using h
  exact (positive_axis (r:=r) he ht hT).ne' (coeff_indep ij hc).1
#print axioms regularity
#print axioms stub
#print axioms no_self_cross
#print axioms only_rejoins_at_end
end
end LQG.Canonical.VarTetra.Arms
