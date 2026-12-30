import LQG.Kinematics.KSRealSurfacePulse
import LQG.Kinematics.KSRealSpatialFluxTomography
import LQG.Kinematics.HaarRefinement
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-! Pinned Mathlib: true Haar L² Weyl operation, its 8π period on
finite cylinders and by density, and a bounded test for inequivalence
of any two unequal ordinary continuous background fields in one chart. -/
noncomputable section
namespace LQG.Kinematics.KS.Bounded
open MeasureTheory Set
open LQG.Kinematics.Graph
open LQG.Kinematics.AnalyticMesh.ManifoldReal (Three)
open Matrices Spatial
def phase (t v:ℝ):ℂ:=Complex.exp (↑(t*v)*Complex.I)
def rotate {E:Type}(g:E→Ports)(i:Axis)(t:ℝ)(A:E→SU2):E→SU2:=fun e=>pulse i (g e) t (A e)
theorem rotate_haar {E:Type}[Fintype E](g:E→Ports)(i:Axis)(t:ℝ):
 MeasurePreserving (rotate g i t) (graphHaar E) (graphHaar E):=by
 apply measurePreserving_pi (fun _:E=>H) (fun _:E=>H)
 intro e
 exact (measurePreserving_mul_right H (turn i (-sign (g e).2) t)).comp
   (measurePreserving_mul_left H (turn i (sign (g e).1) t))
abbrev State (E:Type)[Fintype E]:=Lp ℂ 2 (graphHaar E)
def Weyl {E:Type}[Fintype E](g:E→Ports)(i:Axis)(v t:ℝ)(ψ:State E):State E:=
 phase t v • Lp.compMeasurePreserving (rotate g i t) (rotate_haar g i t) ψ
theorem period_operator {E:Type}[Fintype E](g:E→Ports)(i:Axis)(v:ℝ)(ψ:State E):
 Weyl g i v (8*Real.pi) ψ=phase (8*Real.pi) v • ψ:=by
 have rot:rotate g i (8*Real.pi)=id:=by funext A e;exact period _ _ _
 unfold Weyl;congr 1
 apply Lp.ext
 filter_upwards [Lp.coeFn_compMeasurePreserving ψ (rotate_haar g i (8*Real.pi))] with A e
 simpa [rot,Function.comp_def] using e
/-- Extend the true scalar pulse at one period from the physical
adapted cylinders to their Hilbert completion. -/
theorem close_period {Y:Type}[NormedAddCommGroup Y][NormedSpace ℂ Y](U:Y→L[ℂ]Y)(v:ℝ)
 (D:Set Y)(den:Dense D)(verified:∀x∈D,U x=phase (8*Real.pi) v • x):
 ∀x,U x=phase (8*Real.pi) v • x:=by
 have closed:IsClosed {x:Y|U x=phase (8*Real.pi) v • x}:=isClosed_eq U.continuous (continuous_const.smul continuous_id)
 have cover:closure D⊆{x:Y|U x=phase (8*Real.pi) v • x}:=closure_minimal verified closed
 rw [den.closure_eq] at cover;intro x;exact cover (mem_univ x)
theorem phase_separates {v w:ℝ}(nz:0<|v-w|)(small:|v-w|<1/4):phase (8*Real.pi) v≠phase (8*Real.pi) w:=by
 intro eq
 obtain ⟨k,h⟩:=Complex.exp_eq_exp_iff_exists_int.mp eq
 have im:=congrArg Complex.im h
 push_cast at im
 simp [Complex.mul_im,Complex.add_im,Complex.mul_re] at im
 have f:4*(v-w)=(k:ℝ):=by
   apply mul_right_cancel₀ (show (2:ℝ)*Real.pi≠0 by positivity)
   nlinarith [im]
 obtain ⟨low,hi⟩:=abs_lt.mp small
 have ka:(-1:ℝ)<(k:ℝ):=by linarith
 have kb:(k:ℝ)<1:=by linarith
 have kia:(-1:ℤ)<k:=by exact_mod_cast ka
 have kib:k<(1:ℤ):=by exact_mod_cast kb
 have kz:k=0:=by omega
 rw [kz,Int.cast_zero] at f
 have vv:v-w=0:=by linarith
 simpa [vv] using nz
variable {Y Z:Type}[NormedAddCommGroup Y][NormedAddCommGroup Z][NormedSpace ℂ Y][NormedSpace ℂ Z]
theorem scalar_intertwiner (A:Y→L[ℂ]Z){u v:ℂ}(uv:u≠v)(h:∀x,A (u • x)=v • A x):A=0:=by
 ext x
 have zz:(u-v) • A x=0:=by rw [sub_smul,←h x,map_smul,sub_self]
 exact (smul_eq_zero.mp zz).resolve_left (sub_ne_zero.mpr uv)
theorem inequivalent (b c:Field)(ne:b≠c)(A:Y→L[ℂ]Z)
 (inter:∀(a i:Axis)(p:Three)(h:ℝ),0<h→∀x,
   A (phase (8*Real.pi) (flux b a i p h) • x)=phase (8*Real.pi) (flux c a i p h) • A x):
 A=0:=by
 obtain ⟨a,i,p,h,hp,_,nz,small⟩:=small_rectangle ne (radius:=1) zero_lt_one
 exact scalar_intertwiner A (phase_separates nz small) (inter a i p h hp)
#print axioms period_operator
#print axioms inequivalent
end LQG.Kinematics.KS.Bounded
