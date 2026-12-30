import LQG.Kinematics.AnalyticMeshRealShrinkingWilsonSupport
import Mathlib.Analysis.Calculus.MeanValue
/-! Classical parallel transport really passes the small-loop regularity
test. A single continuous local matrix connection and its parallel
transports along the actual shrinking sides imply W_n→1. No lattice
curvature expansion or presumed area law is inserted. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Tiny
open Set Filter MeasureTheory
open scoped Topology BigOperators
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.ShrinkingLoops
abbrev Mat:=Matrix (Fin 2) (Fin 2) ℂ
def vel (e:Side):Fin 3→ℝ:=match e with | .first=>![0,1,0] | .diagonal=>![0,-1,1] | .last=>![0,0,-1]
theorem speeds (s:Side)(k:Fin 3):‖vel s k‖≤1:=by cases s <;> fin_cases k <;> norm_num [vel]
def tangent (e:Side)(r:ℝ)(i:Fin 3):ℝ:=r*vel e i
def xμ (x:Three):Fin 3→ℝ:=![x.1,x.2.1,x.2.2]
theorem derivative_of_actual_side (r t:ℝ)(s:Side)(i:Fin 3):
 HasDerivAt (fun u=>xμ (path r s u) i) (tangent s r i) t:=by
 have eq:(fun u=>xμ (path r s u) i)=(fun u=>xμ (coord (corner r s)) i+tangent s r i*u):=by
   funext u;cases s <;> fin_cases i <;> simp [xμ,path,coord,corner,point,tangent,vel] <;> ring
 rw [eq];simpa using (hasDerivAt_const t (xμ (coord (corner r s)) i)).add ((hasDerivAt_id t).const_mul (tangent s r i))
def cube3:Set Three:=Icc 0 1
theorem path_in_cube (n:ℕ)(e:Side)(t:ℝ)(b:t∈Icc (0:ℝ) 1):path (radius n) e t∈cube3:=by
 obtain ⟨a,l₁,h₁,l₂,h₂⟩:=spatial_bound (radius_pos n) b e
 have r:radius n≤1:=pow_le_one₀ (by norm_num) (by norm_num)
 exact ⟨⟨a ▸ (radius_pos n).le,l₁,l₂⟩,⟨a.trans_le r,h₁.trans r,h₂.trans r⟩⟩
/-- Pullback dU/dt=U A(γ') in the left-to-right holonomy convention.
Anti-Hermiticity need not be assumed separately: every listed transport
is already an SU(2) matrix. Continuous coefficients on this actual compact
spatial cube, rather than unrelated per-radius bounds, suffice. -/
structure TransportModel (A:Arc Three→SU2) where
 oneForm:Fin 3→Three→Mat
 regular:∀k i j,ContinuousOn (fun p=>oneForm k p i j) cube3
 lift:ℕ→Side→ℝ→SU2
 source:∀n s,lift n s 0=1
 endPoint:∀n s,lift n s 1=A (affineArc (radius_pos n) s)
 ode:∀n s i j t,t∈Icc (0:ℝ) 1→HasDerivWithinAt (fun u=>(lift n s u).val i j)
   (∑a:Fin 2,∑k:Fin 3,(lift n s t).val i a * (oneForm k (path (radius n) s t) a j) * (tangent s (radius n) k:ℂ))
   (Icc (0:ℝ) 1) t
private theorem compact_bounds {X I:Type}[TopologicalSpace X][Fintype I]{K:Set X}(compact:IsCompact K)(f:I→X→ℂ)
 (cont:∀i,ContinuousOn (f i) K):∃C:ℝ,0≤C ∧ ∀i x,x∈K→‖f i x‖≤C:=by
 choose B hB using (fun i=>compact.bddAbove_image (cont i).norm)
 refine ⟨∑i,max 0 (B i),Finset.sum_nonneg (fun _ _=>le_max_left _ _),?_⟩;intro i x hx
 exact ((hB i (mem_image_of_mem _ hx)).trans (le_max_right _ _)).trans (Finset.single_le_sum (f:=fun j=>max 0 (B j)) (fun _ _=>le_max_left _ _) (Finset.mem_univ i))
theorem quantitative {A:Arc Three→SU2}(model:TransportModel A):∃C:ℝ,0≤C ∧ ∀n s i j,
 ‖(A (affineArc (radius_pos n) s)).val i j-(1:Mat) i j‖≤C*radius n:=by
 obtain ⟨B,B0,b⟩:=compact_bounds (K:=cube3) isCompact_Icc
   (fun u:Fin 3×Fin 2×Fin 2=>fun x=>model.oneForm u.1 x u.2.1 u.2.2) (fun u=>model.regular ..)
 obtain ⟨T,T0,v⟩:=compact_bounds (X:=SU2) isCompact_univ
   (fun u:Fin 2×Fin 2=>fun q=>q.val u.1 u.2) (fun _=>by fun_prop)
 refine ⟨6*T*B,by positivity,?_⟩;intro n e i j
 let F':=fun t:ℝ=>∑a:Fin 2,∑k:Fin 3,(model.lift n e t).val i a*(model.oneForm k (path (radius n) e t) a j)*(tangent e (radius n) k:ℂ)
 have deriv:=model.ode n e i j
 have est:∀x∈Ico (0:ℝ) 1,‖F' x‖≤6*T*B*radius n:=by
   intro t ht;have here:=path_in_cube n e t ⟨ht.1,ht.2.le⟩
   have bound (a:Fin 2)(k:Fin 3):‖(model.lift n e t).val i a*(model.oneForm k (path (radius n) e t) a j)*(tangent e (radius n) k:ℂ)‖≤T*B*radius n:=by
     have speed:‖(tangent e (radius n) k:ℂ)‖≤radius n:=by
       rw [Complex.norm_real,tangent,norm_mul,Real.norm_eq_abs,abs_of_pos (radius_pos n)]
       exact mul_le_of_le_one_right (radius_pos n).le (speeds e k)
     rw [norm_mul,norm_mul];exact mul_le_mul (mul_le_mul (v (i,a) _ (mem_univ _)) (b (k,a,j) _ here) (norm_nonneg _) T0) speed (norm_nonneg _) (mul_nonneg T0 B0)
   calc ‖F' t‖≤∑a:Fin 2,∑k:Fin 3,‖(model.lift n e t).val i a*(model.oneForm k (path (radius n) e t) a j)*(tangent e (radius n) k:ℂ)‖:=
           (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a _=>norm_sum_le _ _))
        _≤∑_a:Fin 2,∑_k:Fin 3,T*B*radius n:=Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun k _=>bound a k))
        _=_:=by simp;ring
 have u:=norm_image_sub_le_of_norm_deriv_le_segment_01' deriv est
 simpa only [model.source,model.endPoint] using u
theorem classical_transport {A:Arc Three→SU2}(model:TransportModel A):classicalAtVertex A:=by
 obtain ⟨C,C0,bound⟩:=quantitative model
 have edge (s:Side):Tendsto (fun n=>(A (affineArc (radius_pos n) s)).val) atTop (𝓝 (1:Mat)):=by
   apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr;intro j
   apply tendsto_sub_nhds_zero_iff.mp;apply tendsto_zero_iff_norm_tendsto_zero.mpr
   apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>bound n s i j)
   simpa using (tendsto_const_nhds (x:=C)).mul shrinking
 have prod:Tendsto (fun n=>(U n A).val) atTop (𝓝 (1:Mat)):=by
   simpa only [mul_one] using ((edge .first).mul (edge .diagonal)).mul (edge .last)
 have ij:=((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp prod) 0)) 0)
 simpa [classicalAtVertex,W,LQG.Continuum.MatrixClass.su2HalfTr] using (Complex.continuous_re.tendsto _).comp ij
theorem classical_measure {ν:Measure (Arc Three→SU2)}(models:∀ᵐ A ∂ν,Nonempty (TransportModel A)):law ⟂ₘ ν:=
 singular ν (models.mono (fun _ h=>classical_transport h.some))
#print axioms quantitative
#print axioms classical_transport
#print axioms classical_measure
end LQG.Kinematics.Graph.ManifoldAL.Tiny
