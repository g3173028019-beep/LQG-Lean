import LQG.SpinFoam.DoubleMagneticPair
import LQG.SpinFoam.EdgeChannelInterval

/-! Apply the genuine compact Gauss constraint to either slot of a sewn
Lorentzian amplitude. Projection onto a zero-dimensional invariant space
makes the value vanish at every boundary direction. -/
namespace LQG.SpinFoam.Edge
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset
open scoped ComplexConjugate BigOperators Matrix
noncomputable section

theorem ward_of_rotation (s : Spins) (F:Directions→ℂ) (hF:hasMagnetic s F)
    (rot:∀ h:SU2,∀ v:Directions,F (fun i=>h*v i)=F v) (h:SU2) (q:Ix s) :
    ∑ p,readMag s p F*action s h p q=readMag s q F := by
  let a (p:Ix s):=readMag s p F
  let b (r:Ix s):=∑ p,a p*action s h p r
  have ex (v:Directions) : F v=∑ r,b r*coherentBasis s v r := by
    calc
      _ = F (fun i=>h*v i):=(rot _ _).symm
      _ = ∑ p,a p*(∑ r,action s h p r*coherentBasis s v r) := by
        rw [magnetic_recover s F hF (fun i=>h*v i)];simp only [compact_columns];rfl
      _ = _ := by
        simp_rw [Finset.mul_sum];rw [Finset.sum_comm]
        apply Finset.sum_congr rfl;intro r _;unfold b;rw [Finset.sum_mul]
        apply Finset.sum_congr rfl;intro p _;ring
  change b q=readMag s q F
  rw [show F=(fun v=>∑ r,b r*coherentBasis s v r) from funext ex,read_expansion]

theorem projected_of_rotation (s : Spins) (F:Directions→ℂ) (hF:hasMagnetic s F)
    (rot:∀ h:SU2,∀ v:Directions,F (fun i=>h*v i)=F v) (q:Ix s) :
    ∑ p,readMag s p F*edgeProjector s p q=readMag s q F := by
  change (∑ p,readMag s p F*(∫ h,action s h p q ∂H))=_
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum (f:=fun p h=>readMag s p F*action s h p q) univ
    (fun p _=>((continuous_const.mul (action_cont s p q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  simp_rw [ward_of_rotation s F hF rot];simp

theorem zero_rank_projector (s:Spins) (hn:¬fourAdmissible (s 0) (s 1) (s 2) (s 3)) : edgeProjector s=0 := by
  have hz : Module.finrank ℂ (intertwinerSpace s)=0 := by
    have h := mt (nonzero_intertwiner_iff s).mp hn;omega
  have Hbot : intertwinerSpace s=⊥ := Submodule.subsingleton_iff_eq_bot.mp ((Module.finrank_eq_zero_iff_of_free ℂ _).mp hz)
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  have hi := (edge_projection s).1 x
  rw [Hbot] at hi
  rw [Matrix.mulVecLin_zero,LinearMap.zero_apply]
  exact (Submodule.mem_bot _).mp hi

theorem zero_of_bad_edges (s:Spins) (F:Directions→ℂ) (hF:hasMagnetic s F)
    (rot:∀ h:SU2,∀ v:Directions,F (fun i=>h*v i)=F v)
    (hn:¬fourAdmissible (s 0) (s 1) (s 2) (s 3)) (v:Directions) : F v=0 := by
  have hcoeff (q:Ix s):readMag s q F=0 := by
    have h:=projected_of_rotation s F hF rot q
    simpa [zero_rank_projector s hn] using h.symm
  rw [magnetic_recover s F hF v];simp [hcoeff]

theorem double_bad_zero (γ:ℝ) (D:Boundary) (c:ℕ) (uv:Directions×Directions)
    (hbad:¬fourAdmissible (localSpins D 0) (localSpins D 1) (localSpins D 2) (localSpins D 3) ∨
      ¬fourAdmissible (secondSpins D 0) (secondSpins D 1) (secondSpins D 2) (secondSpins D 3)) : doubleValue γ D c uv=0 := by
  rcases uv with ⟨u,v⟩
  rcases hbad with h|h
  · exact zero_of_bad_edges (localSpins D) (fun u=>doubleValue γ D c (u,v)) (sector_zero γ D c v)
      (fun g d=>joint_rotation γ (secondJoint D v) c g d) h u
  · have rot (g:SU2) (v:Directions) : doubleValue γ D c (u,fun i=>g*v i)=doubleValue γ D c (u,v) := by
      unfold doubleValue jointValue;simp_rw [commute_joints];exact second_rotation .. 
    exact zero_of_bad_edges (secondSpins D) (fun v=>doubleValue γ D c (u,v)) (sector_one γ D c u) rot h v

#print axioms zero_rank_projector
#print axioms double_bad_zero
end
end LQG.SpinFoam.Edge
