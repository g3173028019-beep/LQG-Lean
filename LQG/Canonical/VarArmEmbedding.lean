import LQG.Canonical.VarRegulatorArms
import LQG.Canonical.VarParentGraph

/-! Distinct conical arms do not cross each other, any other old ray,
or the fixed edges of the tetrahedron rim. A global affine functional
recovering the exact edge parameter proves regularity and rules out
a hidden cusp even through the finite-Cʳ piecewise-polynomial joint. -/
namespace LQG.Canonical.VarTetra.Arms
noncomputable section
open Matrix Filter Topology LQG.Geometry.FluxTetrahedron LQG.Canonical.VarTetra.Stub
open LQG.Canonical.VarTetra.Parent
def decodeA (i j:E) (x:V):ℝ:=(9*(x ⬝ᵥ edge i)+3*(x ⬝ᵥ edge j))/8
theorem recovers {i j:E} (ij:i≠j) (A B:ℝ):decodeA i j (A •edge i+B •edge j)=A:=by
  simp [decodeA,add_dotProduct,smul_dotProduct,inner,ij,ij.symm];ring
def parameter (e k:ℝ) (i j:E) (x:V):ℝ:=
  ((k-tr e)*(decodeA i j x-e)+(e+ax e)*decodeA j i x)/(ax e*k+e*tr e)
theorem exact_parameter {i j:E} (ij:i≠j) (r:ℕ) {e k:ℝ} (he:0<e) (hk:0<k) (t:ℝ):
    parameter e k i j (curve r e k i j t)=t:=by
  have det:0<ax e*k+e*tr e:=by unfold ax tr;positivity
  unfold parameter curve;rw [recovers ij,add_comm (a .. •edge i),recovers ij.symm]
  unfold a b;apply (div_eq_iff det.ne').2;ring
theorem never_stationary {i j:E} (ij:i≠j) (r:ℕ) {e k:ℝ} (he:0<e) (hk:0<k) (t:ℝ):
    ¬HasDerivAt (curve r e k i j) 0 t:=by
  have hf:Differentiable ℝ (parameter e k i j):=by unfold parameter decodeA dotProduct;fun_prop
  intro h
  have hz:HasDerivAt (parameter e k i j ∘curve r e k i j) 0 t:=by
    simpa only [map_zero] using (hf _).hasFDerivAt.comp_hasDerivAt t h
  have eq:parameter e k i j ∘curve r e k i j=id:=funext (exact_parameter ij r he hk)
  rw [eq] at hz;have HH:=hz.unique (hasDerivAt_id t);norm_num at HH
theorem plane_intersection {i j k:E} (ij:i≠j) (ik:i≠k) (jk:j≠k) {A B C D:ℝ}
    (h:A •edge i+B •edge j=C •edge i + D •edge k):B=0:=by
  have spare:∀i j k:E,∃l:E,l≠i ∧ l≠j ∧ l≠k:=by decide
  obtain ⟨l,li,lj,lk⟩:=spare i j k
  have q:=congrArg (fun x:V=>x ⬝ᵥ edge j-x ⬝ᵥ edge l) h
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,inner,ij,jk.symm,li.symm,lj.symm,lk.symm,
     if_false,ite_true,eq_self] at q
  linarith
theorem arms_disjoint {i j k:E} (ij:i≠j) (ik:i≠k) (jk:j≠k) (r:ℕ) {e q q' t:ℝ}
    (he:0<e) (hq:0<q) (ht:0<t) (hT:t≤1) (s:ℝ):
    curve r e q i j t≠curve r e q' i k s:=by
  intro H;exact (positive_transverse he hq ht hT).ne' (plane_intersection ij ik jk H)
theorem other_rays {i j k:E} (ij:i≠j) (ik:i≠k) (jk:j≠k) (r:ℕ) {e q t:ℝ}
    (he:0<e) (hq:0<q) (ht:0<t) (hT:t≤1) (s:ℝ):
    curve r e q i j t≠s •edge k:=by
  intro H;have h':curve r e q i j t=(0:ℝ) •edge i+s •edge k:=by simpa using H
  exact (positive_transverse he hq ht hT).ne' (plane_intersection ij ik jk h')
theorem inside (r:ℕ) {e q t:ℝ} (he:0<e) (small:e<1/8) (hq:0<q) (hQ:q≤1/4) (ht:0≤t) (hT:t≤1)
    (i j k:E):0<bary (curve r e q i j t) k:=by
  obtain ⟨z,zT⟩:=bounds r ht hT
  have hz:bend r t≤1:=zT.trans hT
  have hp:0≤ax e:=by unfold ax;positivity
  have hc:0≤tr e:=by unfold tr;positivity
  have A:0≤a r e t:=add_nonneg (mul_nonneg he.le (sub_nonneg.mpr hz)) (mul_nonneg hp (sub_nonneg.mpr zT))
  have B:0≤b r e q t:=add_nonneg (mul_nonneg hc (sub_nonneg.mpr zT)) (mul_nonneg hq.le z)
  have bound:a r e t+b r e q t≤e+ax e+tr e+q:=by
    unfold a b
    linarith [mul_le_mul_of_nonneg_left (by linarith:1-bend r t≤1) he.le,
      mul_le_mul_of_nonneg_left (by linarith:t-bend r t≤1) hp,
      mul_le_mul_of_nonneg_left (by linarith:t-bend r t≤1) hc, mul_le_mul_of_nonneg_left hz hq.le]
  have cube:e^3<(1/8:ℝ)^3:=pow_lt_pow_left₀ small he.le (by decide)
  have tot:a r e t+b r e q t<1:=by unfold ax tr at bound;nlinarith
  unfold bary curve
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,inner]
  split_ifs <;> linarith
#print axioms never_stationary
#print axioms arms_disjoint
#print axioms inside
end
end LQG.Canonical.VarTetra.Arms
