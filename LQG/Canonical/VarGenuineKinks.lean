import LQG.Canonical.VarArmEmbedding
import LQG.Canonical.VarKink

/-! The three designated kink radii really occur on an embedded regular
Cʳ star: endpoint tangent of the bending arm is transverse to the old
radial edge, while its initial outgoing tangent is the prescribed cone. -/
namespace LQG.Canonical.VarTetra.Arms
open Filter Topology Matrix LQG.Geometry.FluxTetrahedron LQG.Canonical.VarTetra.Stub
noncomputable section
theorem end_bend (r:ℕ):HasDerivAt (bend r) (2*(r+1:ℕ)) 1:=by
  have eq:bend r=ᶠ[𝓝 (1:ℝ)] (fun x:ℝ=>(2*x-1)^(r+1)):=by
    filter_upwards [Ioi_mem_nhds (by norm_num: (1/2:ℝ)<1)] with x hx
    have hp:0≤2*x-1:=by change 1/2<x at hx;linarith
    simp [bend,pp,max_eq_left hp]
  have d:HasDerivAt (fun x:ℝ=>2*x-1) 2 1:=by
    simpa using (((hasDerivAt_id' (1:ℝ)).const_mul (2:ℝ)).sub_const 1)
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert d.pow (r+1) using 1 <;> norm_num <;> ring

def da (r:ℕ) (e:ℝ):ℝ:=ax e-2*(r+1:ℕ)*(e+ax e)
def db (r:ℕ) (e k:ℝ):ℝ:=tr e+2*(r+1:ℕ)*(k-tr e)
theorem end_A (r:ℕ) (e:ℝ):HasDerivAt (a r e) (da r e) 1:=by
  have t:=((((hasDerivAt_const (1:ℝ) (1:ℝ)).sub (end_bend r)).const_mul e).add
    (((hasDerivAt_id' (1:ℝ)).sub (end_bend r)).const_mul (ax e)))
  unfold a da;convert t using 1 <;> norm_num <;> ring
theorem end_B (r:ℕ) (e k:ℝ):HasDerivAt (b r e k) (db r e k) 1:=by
  have t:=((((hasDerivAt_id' (1:ℝ)).sub (end_bend r)).const_mul (tr e)).add
      ((end_bend r).const_mul k))
  unfold b db;convert t using 1 <;> norm_num <;> ring
theorem last_tangent (r:ℕ) (e k:ℝ) (i j:E):
    HasDerivAt (curve r e k i j) (da r e •edge i+db r e k •edge j) 1:=
  ((end_A r e).smul_const _).add ((end_B r e k).smul_const _)
theorem negative_projection (r:ℕ) {e:ℝ} (he:0<e):da r e<0:=by
  have hp:0<ax e:=by unfold ax;positivity
  have u:0≤(r:ℝ):=by positivity
  unfold da;push_cast;nlinarith [mul_nonneg u he.le,mul_nonneg u hp.le]
theorem transverse_reattachment {e k:ℝ} (he:0<e) (r:ℕ) {i j:E} (ij:i≠j):
    ¬∃s:ℝ,HasDerivAt (curve r e k i j) (s •edge j) 1:=by
  rintro ⟨s,hs⟩
  have h:da r e •edge i+db r e k •edge j=(0:ℝ) •edge i+s •edge j:=by
    simpa using (last_tangent r e k i j).unique hs
  exact (negative_projection r he).ne (coeff_indep ij h).1
theorem first_tangent {i j:E} (ij:i≠j) (r:ℕ) (e k:ℝ):
    HasDerivAt (curve r e k i j) ((e*coneScale e) •child e i j) 0:=by
  have eq:curve r e k i j=ᶠ[𝓝 (0:ℝ)] fun t=>e •edge i + (t*(e*coneScale e)) •child e i j:=by
    filter_upwards [Iio_mem_nhds (by norm_num :(0:ℝ)<1/2)] with t ht
    exact stub ij r e k t (le_of_lt (show t<1/2 from ht))
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (e*coneScale e)).smul_const (child e i j)).const_add (e •edge i))
#print axioms first_tangent
#print axioms transverse_reattachment
end
end LQG.Canonical.VarTetra.Arms
