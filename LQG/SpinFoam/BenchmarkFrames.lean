import LQG.SpinFoam.FutureFrames
import LQG.SpinFoam.BenchmarkPhases

/-! Explicit spin frames for the nondegenerate Lorentzian 5:2 simplex. The
5-to-2 area ratio comes from the intrinsic triangles, not its Gram trace. -/
namespace LQG.SpinFoam.Benchmark
open Complex Matrix Finset
open scoped BigOperators
noncomputable section

def cBase : ℝ := 5/Real.sqrt 22
def sBase : ℝ := Real.sqrt 3/Real.sqrt 22
def cSide : ℝ := 13/11
def sSide : ℝ := -4*Real.sqrt 3/11
def cFace (e : Face) := if baseClass e then cBase else cSide
def sFace (e : Face) := if baseClass e then sBase else sSide

def normal : Tet→Four := Fin.cases baseN (fun i => (Real.sqrt 22)⁻¹ • sideN i)

theorem mink_scalars (r s : ℝ) (v w : Four) : mink (r • v) (s • w)=r*s*mink v w := by
  simp [mink,eu];ring

theorem norm_normal (a : Tet) : mink (normal a) (normal a)= -1 := by
  refine Fin.cases norm_baseN (fun i => ?_) a
  change mink (_ • sideN i) (_ • sideN i)= -1
  rw [mink_scalars,norm_sideN,←sq,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤22)]
  norm_num

theorem future_normal (a : Tet) : 0<(normal a).1+1 := by
  refine Fin.cases (by norm_num [normal,baseN]) (fun i => ?_) a
  change 0<(Real.sqrt 22)⁻¹*5+1
  positivity

def frames (a : Tet) : Frame := futureFrame (normal a) (norm_normal a) (future_normal a)
theorem frames_gram (a : Tet) : boostGram (frames a)=hermitianFour (normal a) :=
  futureFrame_gram .. 

theorem normal_c_between (a b : Tet) (h : a<b) :
     -mink (normal a) (normal b) = cFace ⟨(a,b),h⟩ := by
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact absurd h (lt_irrefl _)
    | succ j =>
      change -mink baseN (_ • sideN j)=cBase
      have H := mink_scalars 1 (Real.sqrt 22)⁻¹ baseN (sideN j)
      rw [one_smul,base_side_pair] at H
      rw [H,cBase];ring
  | succ i =>
    induction b using Fin.cases with
    | zero => exact absurd h (Fin.not_lt_zero _)
    | succ j =>
      have hij : i≠j := (Fin.succ_lt_succ_iff.mp h).ne
      change -mink (_ • sideN i) (_ • sideN j)=cSide
      rw [mink_scalars,normal_pair i j hij,←sq,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤22)]
      norm_num [cSide]

theorem face_trace (e : Face) :
    (boostGram ((frames e.val.1)⁻¹*frames e.val.2)).trace=2*(cFace e:ℂ) := by
  rw [relative_trace_from_normals,frames_gram,frames_gram,normal_trace_pair]
  push_cast
  have H := normal_c_between e.val.1 e.val.2 e.property
  have H' := congrArg (fun x:ℝ => (x:ℂ)) H
  push_cast at H'
  linear_combination 2*H'

theorem cs_unit (e : Face) : (cFace e)^2-(sFace e)^2=1 := by
  unfold cFace sFace
  split
  · simp [cBase,sBase,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤22),Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    norm_num
  · norm_num [cSide,sSide,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem cs_pos (e : Face) : 0<cFace e ∧ sFace e≠0 := by
  unfold cFace sFace
  split <;> dsimp [cBase,sBase,cSide,sSide] <;> constructor <;> positivity

def eigenRatio (e : Face) := cFace e+sFace e

theorem eigen_pos (e : Face) : 0<eigenRatio e := by
  have h := cs_unit e
  obtain ⟨hc,_⟩ := cs_pos e
  unfold eigenRatio
  by_contra! hn
  have h' : 0≤-(cFace e+sFace e) := by linarith
  have h'' : 0≤cFace e-sFace e := by linarith
  nlinarith [mul_nonneg h' h'']

theorem eigen_inv (e : Face) : (eigenRatio e)⁻¹=cFace e-sFace e := by
  apply inv_eq_of_mul_eq_one_right
  unfold eigenRatio
  nlinarith [cs_unit e]

theorem eigen_trace (e : Face) :
    (boostGram ((frames e.val.1)⁻¹*frames e.val.2)).trace=(eigenRatio e:ℂ)+(eigenRatio e:ℂ)⁻¹ := by
  rw [face_trace,←ofReal_inv,eigen_inv,eigenRatio];push_cast;ring

#print axioms normal_c_between
#print axioms eigen_trace
end
end LQG.SpinFoam.Benchmark
