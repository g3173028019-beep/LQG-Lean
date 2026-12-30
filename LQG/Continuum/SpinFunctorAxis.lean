import LQG.Kinematics.PhysicalSpinCasimir
/-! Equivariance of the actual differential of Symⁿ and identification of
its z-generator in the same magnetic indexing (k spins down) used by
the compressed SL₂(C) integrals. -/
noncomputable section
open Matrix Complex
namespace LQG.Continuum.BoostJet
open LQG.Kinematics.Graph.SpinDiff
open Lightlike.SU2 (spinMat spinMat_mul spinMat_diagonal spinMat_conjTranspose)
set_option maxHeartbeats 400000 in
theorem small_conjugate (n:ℕ) (q a:Two) (hq:q*qᴴ=1):
    small n (q*a*qᴴ)=spinMat n q*small n a*(spinMat n q)ᴴ:=by
  let p:ℝ→Two:=fun r=>1+(r:ℂ) • a
  have p0:p 0=1:=by simp [p]
  have dp(i j):HasDerivAt (fun t=>p t i j) (a i j) 0:=by
    simpa [p] using (((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const (a i j)).const_add ((1:Two) i j))
  have h:(fun r=>q*p r*qᴴ) 0=1:=by simp [p0,hq]
  have d:=tan_rmul (tan_lmul dp q) qᴴ
  ext i j
  have v:=spin_tangent (n:=n) h d i j
  have w:=tan_rmul (tan_lmul (spin_tangent (n:=n) p0 dp) (spinMat n q)) ((spinMat n q)ᴴ) i j
  change HasDerivAt (fun t=>spinMat n (q*p t*qᴴ) i j) (small n (q*a*qᴴ) i j) 0 at v
  have e:(fun t=>spinMat n (q*p t*qᴴ) i j)=(fun t=>(spinMat n q*spinMat n (p t)*(spinMat n q)ᴴ) i j):=by
    funext t;rw [spinMat_mul,spinMat_mul,spinMat_conjTranspose]
  rw [e] at v
  exact v.unique w

private def pencil (r:ℝ):Two:=diagonal ![(1:ℂ)+(r:ℂ)/2,1-(r:ℂ)/2]
theorem longitudinal_generator (n:ℕ):J n .z=diagonal (fun k:Fin (n+1)=>(n:ℂ)/2-k.val):=by
  have p0:pencil 0=1:=by ext i j;fin_cases i <;> fin_cases j <;> norm_num [pencil,diagonal_apply]
  have dh:HasDerivAt (fun t:ℝ=>(t:ℂ)/2) (1/2:ℂ) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.div_const (2:ℂ))
  have dp(i j):HasDerivAt (fun t=>pencil t i j) (half .z i j) 0:=by
    fin_cases i <;> fin_cases j
    · change HasDerivAt (fun t:ℝ=>1+(t:ℂ)/2) (1/2:ℂ) 0;exact dh.const_add _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · change HasDerivAt (fun t:ℝ=>1-(t:ℂ)/2) (-1/2:ℂ) 0
      convert (hasDerivAt_const (0:ℝ) (1:ℂ)).sub dh using 1 <;> first |rfl|ring
  ext i j;have h:=spin_tangent (n:=n) p0 dp i j
  simp only [pencil,spinMat_diagonal,Matrix.cons_val_zero,Matrix.cons_val_one] at h
  by_cases he:i=j
  · subst j;simp only [diagonal_apply_eq] at h ⊢
    have hk:i.val≤n:=Nat.lt_succ_iff.mp i.isLt
    have left:=((dh.const_add 1).pow (n-i.val))
    have right:=(((hasDerivAt_const (0:ℝ) (1:ℂ)).sub dh).pow i.val)
    have d:=left.mul right
    have d':HasDerivAt (fun t:ℝ=>((1:ℂ)+(t:ℂ)/2)^(n-i.val)*(1-(t:ℂ)/2)^i.val) ((n:ℂ)/2-i.val) 0:=by
      convert d using 1 <;> first | rfl | (simp [Nat.cast_sub hk];ring)
    exact h.unique d'
  · simp only [diagonal_apply_ne _ he] at h ⊢;exact h.unique (hasDerivAt_const _ _)
#print axioms small_conjugate
#print axioms longitudinal_generator
end LQG.Continuum.BoostJet
