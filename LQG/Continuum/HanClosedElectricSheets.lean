import LQG.Continuum.HanElectricOccupation
/-! Project the *whole* original finite-cutoff microscopic state sum, not
an isolated zero-boost Wilson action, onto closed electric center fluxes at
fixed arbitrary Lorentzian boosts. Haar averaging precedes any large-area
or volume limit, and all discarded finite occupation terms vanish exactly. -/
noncomputable section
open Finset MeasureTheory Matrix
namespace LQG.Continuum.HanPolar
open CubeStar HanFace LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem link_corner_cont (δ:Axis→V)(v:V)(d:Plane)(k:Fin 4):Continuous (brot δ v d k):=by
  fin_cases k <;> simp only [brot,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons] <;>
     first|exact continuous_apply _|exact (continuous_apply _).inv
theorem read_cont (δ:Axis→V)(v:V)(d:Plane)(n:ℕ)(g:ℝ)(X:Fld V):
 Continuous (readSpin δ v d n g X):=by
  have c(k:Fin 4):Continuous (fun U:Links V=>spinFactor δ g n v d X U k):=
    continuous_const.matrix_mul ((Spin.Dc n).comp (link_corner_cont δ v d k))
  exact ((c 0).matrix_mul ((c 1).matrix_mul ((c 2).matrix_mul (c 3)))).matrix_trace.div_const _
theorem mono_integrable (δ:Axis→V)(g l:ℝ){A:ℕ}(N:Occupied V A)(X:Fld V):
 Integrable (monoLattice δ g l N X) (linkRotations V):=by
  have C:Continuous (monoLattice δ g l N X):=by
    unfold monoLattice;apply continuous_finsetProd;intro p _
    unfold monoFace;apply Continuous.div_const;apply Continuous.const_mul
    apply continuous_finsetProd;intro i _;exact (read_cont δ p.1 p.2 _ g X).pow _
  exact C.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem reject_boundary [DecidableEq V](δ:Axis→V)(g l:ℝ){A:ℕ}(N:Occupied V A)(X:Fld V)(h:¬electricClosed δ N):
 (∫U,monoLattice δ g l N X U ∂linkRotations V)=0:=by
  unfold electricClosed at h;push_neg at h
  obtain ⟨e,h⟩:=h;exact odd_vanish δ (singleEdge e) g l N X h
def closedAssignments [DecidableEq V](δ:Axis→V)(A:ℕ):Finset (Occupied V A):=by
  classical
  exact (assignments V A).filter (electricClosed δ)
theorem closed_projection [DecidableEq V](δ:Axis→V)(A:ℕ)(l g:ℝ)(Y:BField V):
 (∫U,model δ A l g (Y,U) ∂linkRotations V)=
 ∑N∈closedAssignments δ A,∫U,monoLattice δ g l N (fieldOf Y) U ∂linkRotations V:=by
  classical
  unfold closedAssignments
  simp_rw [←original_global,lattice_sum]
  rw [integral_finsetSum _ (fun N _=>mono_integrable δ g l N (fieldOf Y)),Finset.sum_filter]
  apply sum_congr rfl;intro N _
  by_cases h:electricClosed δ N
  · simp [h]
  · simp [h,reject_boundary δ g l N (fieldOf Y) h]
#print axioms reject_boundary
#print axioms closed_projection
end LQG.Continuum.HanPolar
