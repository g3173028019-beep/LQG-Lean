import LQG.Canonical.UpstreamMomentumADM
import LQG.Canonical.LegendreADM
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Real metric variations g_s=I+sB in a Cartesian spatial chart.
Use the actual transferred coordinate Christoffels. Pull one power of s
out of their *spatial* derivatives; prove continuity of the remaining
parameter-space function rather than exchanging derivatives by assertion. -/
namespace LQG.Canonical.ADMVariation
open Matrix LQG.Canonical.Vendor.Lightlike Filter Topology
noncomputable section
abbrev Param := ℝ×V3
abbrev Tensor := V3→M3
def regular (B:Tensor) := ∀ i j,ContDiff ℝ 2 (fun x=>B x i j)
def curve (B:Tensor) (s:ℝ) (x:V3) : M3 := 1+s • B x
def invG (B:Tensor) (i j:Coord) (p:Param) : ℝ := (curve B p.1 p.2)⁻¹ i j
def delta (B:Tensor) (i j k:Coord) (x:V3) :=
  pd j (fun y=>B y i k) x+pd k (fun y=>B y i j) x-pd i (fun y=>B y j k) x

def factoredChris (B:Tensor) (i j k:Coord) (p:Param) :=
  (1/2:ℝ)*∑l,invG B i l p*delta B l j k p.2

theorem curve_zero (B:Tensor) (x:V3) : curve B 0 x=1 := by simp [curve]
theorem metric_pd (B:Tensor) (hb:regular B) (s:ℝ) (x:V3) (a i j:Coord) :
    pd a (fun y=>curve B s y i j) x=s*pd a (fun y=>B y i j) x := by
  change fderiv ℝ (fun y=>(1:M3) i j+s*B y i j) x (Pi.single a 1)=_
  have h : DifferentiableAt ℝ (fun y=>s*B y i j) x :=
    (differentiableAt_const s).mul ((hb i j).differentiable (by norm_num) x)
  rw [fderiv_fun_add (differentiableAt_const _) h,fderiv_const_mul
    ((hb i j).differentiable (by norm_num) x) s]
  simp [pd]

theorem christoffel_factor (B:Tensor) (hb:regular B) (s:ℝ) (x:V3) (i j k:Coord) :
    Vendor.Lightlike.christoffel (curve B s) i j k x=s*factoredChris B i j k (s,x) := by
  simp [Vendor.Lightlike.christoffel,metric_pd B hb,factoredChris,invG,delta,Fin.sum_univ_three]
  ring

theorem inv_regular (B:Tensor) (hb:regular B) (x:V3) (i j:Coord) :
    ContDiffAt ℝ 1 (invG B i j) (0,x) := by
  let M := fun p:Param=>curve B p.1 p.2
  have h (a b:Coord):ContDiff ℝ 1 (fun p:Param=>M p a b) := by
    change ContDiff ℝ 1 (fun p:Param=>(1:M3) a b+p.1*B p.2 a b)
    have hh : ContDiff ℝ 1 (fun y=>B y a b) := (hb a b).of_le (by norm_num)
    exact contDiff_const.add (contDiff_fst.mul (hh.comp contDiff_snd))
  have hdet : ContDiff ℝ 1 (fun p:Param=>(M p).det) := by simp only [Matrix.det_fin_three]; fun_prop
  have ha : ContDiff ℝ 1 (fun p:Param=>(M p).adjugate i j) := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;> fun_prop
  have hn : (M (0,x)).det≠0 := by simp [M,curve_zero]
  have z:= (hdet.contDiffAt.inv hn).mul (ha.contDiffAt (x:=(0,x)))
  have eqn : invG B i j=fun p:Param=>(M p).det⁻¹*(M p).adjugate i j := by
    funext p; simp [invG,M,Matrix.inv_def,Ring.inverse_eq_inv]
  rw [eqn]; exact z

theorem delta_reg (B:Tensor) (hb:regular B) (i j k:Coord) : ContDiff ℝ 1 (delta B i j k) := by
  have h (a b c:Coord): ContDiff ℝ 1 (pd a (fun y=>B y b c)) :=
    ((hb b c).fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  exact ((h j i k).add (h k i j)).sub (h i j k)

theorem chris_regular (B:Tensor) (hb:regular B) (x:V3) (i j k:Coord) :
    ContDiffAt ℝ 1 (factoredChris B i j k) (0,x) :=
  contDiffAt_const.mul (ContDiffAt.sum (fun l _=>(inv_regular B hb x i l).mul
    ((delta_reg B hb l j k).comp contDiff_snd).contDiffAt))

#print axioms christoffel_factor
#print axioms chris_regular
end
end LQG.Canonical.ADMVariation
