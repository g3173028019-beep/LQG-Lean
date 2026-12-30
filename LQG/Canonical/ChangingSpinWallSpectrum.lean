import LQG.Canonical.ChangingSpinWallHilbert
import LQG.Canonical.ChangingSpinPoissonDomination
/-! Root Green response of the new spin-one forward cone and an explicit
region without singular spectral weight, for a measure representing
that cone. A spectral measure for an *interior* dressed graph vertex with
its parent attached is not a measure representing this Dirichlet cone. -/
namespace LQG.Canonical.ChangingSpinTree.HilbertWall
noncomputable section
open MeasureTheory Filter HilbertCavity Set PoissonOrder
open scoped InnerProductSpace Topology
def mOne(g x y:ℝ)(hy:0<y):ℂ:=bare g x y hy /den g x y hy

theorem root_adjust_ket (i:ℂ):adjust i (ket [])=i •ket []:=by
  apply lp.ext;funext w;rw [adjust_apply,ket_coeff]
  cases w <;>simp [WallTransfer.rootScale,ket_coeff]

theorem actual_mOne(g x y:ℝ)(hy:0<y):
    inverse g x y hy (ket []) []=mOne g x y hy:=by
  let u:=resp g x y hy (ket [])
  let A:=16*Dg g 1-Dg g 2-15*spectralZ x y
  have dA:den g x y hy=16+A*u []:=by
    rw [show A= -15*(spectralZ x y-(center g:ℂ)) from center_coeff g x y]
    change 16-15*(spectralZ x y-(center g:ℂ))*u []=16+ -15*(spectralZ x y-(center g:ℂ))*u [];ring
  have e:resp g x y hy (adjust (1/4) (ket []))=(1/4:ℂ) •u:=by
    rw [root_adjust_ket,resp,map_smul,smul_neg];rfl
  unfold inverse
  rw [adjust_apply]
  change (1/4:ℂ)*(resp g x y hy (adjust (1/4) (ket [])) []-
    (A*resp g x y hy (adjust (1/4) (ket [])) []/den g x y hy)*u [])=u []/den g x y hy
  rw [e]
  change (1/4:ℂ)*((1/4)*u []-(A*((1/4)*u [])/den g x y hy)*u [])=u []/den g x y hy
  field_simp [den_nonzero g x y hy]
  rw [dA];ring

theorem mOne_bound(g x y r:ℝ)(hy:0<y)
    (rad:‖spectralZ x y-(center g:ℂ)‖≤r):
    (16*dn-15*r)*‖mOne g x y hy‖≤1:=by
  let m:=bare g x y hy;let t:=spectralZ x y-(center g:ℂ)
  have old:=disk g (by simp [spectralZ,hy.ne']) (SpineGreen.operator_graph g x y hy (ket []))
  have W:dn*‖m‖≤1:=by
    change dn*‖-(SpineGreen.operator g x y hy (ket []) [])‖≤1;simpa only [norm_neg] using old.le
  have rel:(16-15*t*m)*mOne g x y hy=m:=by
    change den g x y hy*(m/den g x y hy)=m;field_simp [den_nonzero g x y hy]
  exact WallTransfer.local_bound magn (by norm_num [magn]) (by norm_num [magn])
    dn r t m (mOne g x y hy) (by unfold dn;positivity) W rad rel

def WallLaw (g:ℝ)(μ:Measure ℝ):Prop:=
  ∀x y:ℝ,(hy:0<y)→PoissonOrder.response μ y x= -(mOne g x y hy).im

/-- A literal local domination inequality for every test set, not just
individual intervals or pointwise absence of eigenvalue atoms. The constant
is conservative (no appeal to a sharper 1/π density inversion). -/
theorem local_measure (g r:ℝ)(rpos:0<16*dn-15*r)(μ:Measure ℝ)[IsFiniteMeasure μ]
    (law:WallLaw g μ)(s:Set ℝ)(inside:∀x∈s,|x-center g|<r):
    μ s ≤ (ENNReal.ofReal ((16*dn-15*r)⁻¹) • (volume:Measure ℝ)) s:=by
  apply subset_dom μ (inv_nonneg.mpr rpos.le) s
  intro x hx
  have hr:0<r-|x-center g|:=sub_pos.mpr (inside x hx)
  filter_upwards [Ioc_mem_nhdsGT hr] with y hy
  have est:‖spectralZ x y-(center g:ℂ)‖≤|x-center g|+y:=by
    rw [show spectralZ x y-(center g:ℂ)=((x-center g:ℝ):ℂ)+(y:ℂ)*Complex.I by
      simp [spectralZ];ring]
    simpa [norm_mul,Real.norm_eq_abs,abs_of_pos hy.1] using
      norm_add_le (((x-center g:ℝ):ℂ)) ((y:ℂ)*Complex.I)
  have b:=mOne_bound g x y r hy.1 (est.trans (by linarith only [hy.2]))
  rw [law x y hy.1]
  have ni:-(mOne g x y hy.1).im≤‖mOne g x y hy.1‖:=by
    simpa only [Complex.neg_im,norm_neg] using Complex.im_le_norm (-(mOne g x y hy.1))
  exact ni.trans (by rw [←one_div];apply (le_div_iff₀ rpos).mpr;simpa only [mul_comm] using b)

#print axioms actual_mOne
#print axioms mOne_bound
#print axioms local_measure
end
end LQG.Canonical.ChangingSpinTree.HilbertWall
