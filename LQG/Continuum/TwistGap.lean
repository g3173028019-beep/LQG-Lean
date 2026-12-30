import LQG.Continuum.PeriodicTwist
import LQG.Continuum.TwistRealization
import LQG.Continuum.PositiveVolume
/-! The nonorthogonal SU(2) four-cycle twists are *uniformly separated*
from every actual quadruple of holonomies. Compactness is used only in
this fixed four-matrix space, so its constant is independent of lattice
size and microscopic Casimir cutoff. No numerical gap size asserted. -/
noncomputable section
open Matrix Set
open scoped Topology BigOperators Matrix.Norms.L2Operator
namespace LQG.Continuum.Sheet.Twist
open LQG.Kinematics.Graph LQG.Continuum.Cube
abbrev Label:=Fin 6→F
def obstruction (b:Label):F:=pf (b 0) (b 1) (b 2) (b 3) (b 4) (b 5)
def residual (b:Label) (g:Dir→SU2) (p:Fin 6):ℝ:=
  opdist (g (planes p).1*g (planes p).2) (phase (b p)*(g (planes p).2*g (planes p).1))
def mismatch (b:Label) (g:Dir→SU2):ℝ:=∑p:Fin 6,residual b g p

theorem opdist_zero {A B:SU2}:opdist A B=0 ↔ A=B:=by
  unfold opdist;rw [norm_eq_zero,sub_eq_zero];exact Subtype.val_inj

theorem residual_cont (b:Label) (p:Fin 6):Continuous (fun g:Dir→SU2=>residual b g p):=by
  unfold residual opdist
  apply Continuous.norm;apply Continuous.sub
  · apply continuous_subtypeVal.comp;exact (continuous_apply _).mul (continuous_apply _)
  · apply continuous_subtypeVal.comp;exact continuous_const.mul ((continuous_apply _).mul (continuous_apply _))
theorem mismatch_pos {b:Label} (hb:obstruction b≠0) (g:Dir→SU2):0 < mismatch b g:=by
  have hn (p:Fin 6):0≤residual b g p:=norm_nonneg _
  apply lt_of_le_of_ne (Finset.sum_nonneg (fun p _=>hn p))
  intro hz
  have he:=((Fintype.sum_eq_zero_iff_of_nonneg hn).mp hz.symm)
  have h (p:Fin 6):Rel (b p) (g (planes p).1) (g (planes p).2):=opdist_zero.mp (congrFun he p)
  exact hb (pfaffian_zero (h 0) (h 1) (h 2) (h 3) (h 4) (h 5))

theorem uniform_frustration:∃κ:ℝ,0<κ ∧ ∀b:Label,obstruction b≠0→∀g:Dir→SU2,κ ≤ mismatch b g:=by
  classical
  have ha (b:Label):∃c:ℝ,0<c ∧ (obstruction b≠0→∀g:Dir→SU2,c ≤ mismatch b g):=by
    by_cases hb:obstruction b=0
    · exact ⟨1,one_pos,fun h=>False.elim (h hb)⟩
    · have hcont:Continuous (mismatch b):=continuous_finsetSum _ fun p _=>residual_cont b p
      obtain ⟨g,_,hmin⟩:=isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
      exact ⟨_,mismatch_pos hb g,fun _ u=>hmin (Set.mem_univ u)⟩
  choose δ hpos hlow using ha
  obtain ⟨b,_,hmin⟩:=Set.exists_min_image (Set.univ:Set Label) δ (Set.toFinite _) Set.univ_nonempty
  exact ⟨δ b,hpos b,fun c hc g=>(hmin c (Set.mem_univ c)).trans (hlow c hc g)⟩
#print axioms uniform_frustration
end LQG.Continuum.Sheet.Twist
