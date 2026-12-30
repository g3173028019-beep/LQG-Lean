import LQG.Kinematics.AnalyticMeshGridTangentODE
import LQG.Kinematics.AnalyticMeshRealPlateStrongLimit
import Mathlib.Analysis.Calculus.MeanValue
/-! Direct opposite limit from a single classical parallel-transport
connection over the same macroscopic square as the AL distribution.
No smooth-curvature expansion is assumed: bounded potential is enough. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate
open MeasureTheory Set Filter
open scoped Topology
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.AnalyticMesh.FaceElimination
open WilsonMatrix.HiddenLink (quaternion)
open GeneralAnalyticAL (quat_one)
open SpatialPW (travel_code)
open LQG.Continuum.MatrixClass (su2HalfTr)
abbrev box3:Set Three:=Set.Icc 0 1
theorem contained (k:ℕ)(e:Grid.Edges (k+1))(t:ℝ)(st:t∈Icc (0:ℝ) 1):(arc (pitch_pos k) e).path t∈box3:=by
 have v (i:Fin (k+2)):0≤Grid.level (pitch k) i.val ∧ Grid.level (pitch k) i.val≤1:=by
   have lo:=Grid.mono (pitch k) (pitch_pos k) (Nat.zero_le i.val)
   have hi:=Grid.mono (pitch k) (pitch_pos k) (show i.val≤k+1 by omega)
   simpa [Grid.level,outer_size] using And.intro lo hi
 have w (i:Fin (k+1)):0≤Grid.interp (pitch k) i.val t ∧ Grid.interp (pitch k) i.val t≤1:=by
   have d:=Grid.range (pitch k) (pitch_pos k) i.val st
   exact ⟨(v i.castSucc).1.trans d.1,d.2.trans (v i.succ).2⟩
 cases e with
 | inl ij=>rcases ij with ⟨i,j⟩;exact ⟨⟨(w i).1,(v j).1,le_rfl⟩,⟨(w i).2,(v j).2,zero_le_one⟩⟩
 | inr ij=>rcases ij with ⟨i,j⟩;exact ⟨⟨(v i).1,(w j).1,le_rfl⟩,⟨(v i).2,(w j).2,zero_le_one⟩⟩
def dir {n:ℕ}:Grid.Edges n→Bool | .inl _=>false | .inr _=>true
/-- pot false and true are the spatial x- and y-components in the
same local trivialisation; n enters only via the actual path/tangent.
All regular connections on this compact chart have such bounds. -/
structure Classical (A:Arc Three→SU2) where
 pot:Bool→Three→PetalOrientation.V ℝ
 continuous:∀d,ContinuousOn (fun x=>Real.sqrt ((pot d x).dot (pot d x))) box3
 lift:∀k,Grid.Edges (k+1)→ℝ→SU2
 initial:∀k e,lift k e 0=1
 endpoint:∀k e,lift k e 1=A (arc (pitch_pos k) e)
 ode:∀k e i t,t∈Icc (0:ℝ) 1→HasDerivWithinAt (fun u=>Grid.Classic.coord (quaternion (lift k e u)).val i)
   (Grid.Classic.coord (Grid.Classic.pullback (quaternion (lift k e t)) (pitch k)
      (pot (dir e) ((arc (pitch_pos k) e).path t))) i) (Icc (0:ℝ) 1) t
theorem genuine_speed {A:Arc Three→SU2}(T:Classical A):∃C:ℝ,0≤C ∧ ∀k e,
 Grid.Chord.delta (quaternion (A (arc (n:=k+1) (pitch_pos k) e)))≤2*(pitch k*C)^2:=by
 choose B bound using fun d=>isCompact_Icc.bddAbove_image (T.continuous d)
 let C:=max 0 (B false)+max 0 (B true)
 have c0:0≤C:=add_nonneg (le_max_left ..) (le_max_left ..)
 have norm (d:Bool)(x:Three)(hx:x∈box3):Real.sqrt ((T.pot d x).dot (T.pot d x))≤C:=by
   have b:=bound d (Set.mem_image_of_mem _ hx)
   cases d <;> dsimp [C] <;> linarith [le_max_right 0 (B false),le_max_right 0 (B true),le_max_left 0 (B false),le_max_left 0 (B true)]
 refine ⟨C,c0,?_⟩;intro k e
 have component (i:Grid.Classic.Slot):|Grid.Classic.coord (quaternion (A (arc (pitch_pos k) e))).val i-Grid.Classic.coord (1:PetalOrientation.Spin ℝ).val i|≤pitch k*C:=by
   have realbound (t:ℝ)(seg:t∈Ico (0:ℝ) 1):‖Grid.Classic.coord (Grid.Classic.pullback (quaternion (T.lift k e t)) (pitch k) (T.pot (dir e) ((arc (pitch_pos k) e).path t))) i‖≤pitch k*C:=by
     let v:=T.pot (dir e) ((arc (pitch_pos k) e).path t)
     have v0:0≤v.dot v:=by dsimp [PetalOrientation.V.dot];positivity
     have vb:=norm (dir e) _ (contained k e t ⟨seg.1,seg.2.le⟩)
     have b:v.dot v≤C*C:=by nlinarith [Real.sq_sqrt v0,sq_nonneg (C-Real.sqrt (v.dot v)),mul_self_le_mul_self (Real.sqrt_nonneg _) vb]
     have d:=Grid.Classic.derivative_square (quaternion (T.lift k e t)) (pitch k) C v b i
     rw [Real.norm_eq_abs];apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (pitch_pos k).le c0)).mp
     simpa [sq_abs,pow_two,v] using d
   have finite:=norm_image_sub_le_of_norm_deriv_le_segment_01' (T.ode k e i) realbound
   simpa only [T.initial,T.endpoint,quat_one,Real.norm_eq_abs] using finite
 have all:=Grid.Classic.four_errors (quaternion (A (arc (pitch_pos k) e))) ((pitch k*C)^2) (fun i=>by
   have v:=component i;have h:=mul_self_le_mul_self (abs_nonneg _) v;simpa [←pow_two,sq_abs] using h)
 have id:=Grid.Chord.two_delta (quaternion (A (arc (pitch_pos k) e)))
 nlinarith
theorem classical_defect {A:Arc Three→SU2}(T:Classical A):Tendsto (fun k=>defect k A) atTop (𝓝 0):=by
 obtain ⟨C,c0,edge⟩:=genuine_speed T
 have per (k:ℕ)(f:Grid.Faces (k+1)):0≤1-su2HalfTr (unit_mesh k A f) ∧ 1-su2HalfTr (unit_mesh k A f)≤32*(pitch k*C)^2:=by
   let g:=fun e:Grid.Edges (k+1)=>quaternion (A (arc (pitch_pos k) e))
   have q:=Grid.Chord.square g f (2*(pitch k*C)^2) (edge k)
   have h:quaternion (unit_mesh k A f)=(Grid.face f).val g:=(travel_code _ _).trans (FaceElimination.walked _ _)
   change 0≤Grid.Chord.delta (quaternion _) ∧ Grid.Chord.delta (quaternion _)≤_;rw [h];exact ⟨q.1,by linarith [q.2]⟩
 have weights (k:ℕ): (∑_f:Grid.Faces (k+1),(pitch k)^2)=1:=by simp [Grid.Faces,pitch];push_cast;field_simp <;> ring
 have bounds (k:ℕ):0≤defect k A ∧ defect k A≤32*(pitch k*C)^2:=by
   have representation:defect k A=∑f:Grid.Faces (k+1),(pitch k)^2*(1-su2HalfTr (unit_mesh k A f)):=by
     simp only [mul_sub,mul_one,Finset.sum_sub_distrib,weights,defect,fluct,weighted]
   rw [representation];refine ⟨Finset.sum_nonneg (fun f _=>mul_nonneg (sq_nonneg _) (per k f).1),?_⟩
   calc _≤∑_f:Grid.Faces (k+1),(pitch k)^2*(32*(pitch k*C)^2):=Finset.sum_le_sum (fun f _=>mul_le_mul_of_nonneg_left (per k f).2 (sq_nonneg _))
        _=_:=by rw [←Finset.sum_mul,weights,one_mul]
 have h:Tendsto pitch atTop (𝓝 0):=by simpa [pitch,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat: Tendsto (fun n:ℕ=>1/((n:ℝ)+1)) atTop (𝓝 0))
 exact squeeze_zero (fun k=>(bounds k).1) (fun k=>(bounds k).2) (by simpa using tendsto_const_nhds.mul ((h.mul (tendsto_const_nhds (x:=C))).pow 2))
#print axioms genuine_speed
#print axioms classical_defect
end LQG.Kinematics.Graph.ManifoldAL.Plate
