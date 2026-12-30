import LQG.Canonical.ChangingSpinTree
import Mathlib.Analysis.Normed.Operator.Compact.Basic
/-! Infinite graph degeneracy obstructs compact resolvent even with the
Lorentzian term: repeatedly create the minus child at terminal j=1/2.
The graph depth grows, but the column norm of the shifted FULL vertex
stays bounded. Distinct physical history states remain separated in norm.
This says nothing by itself about continuous versus essential point
spectrum, or about bounce trajectories. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Topology
def radius(g:ℝ)(z:ℂ):ℝ:=‖(d g:ℂ)-z‖+‖(up:ℂ)‖+2*‖(dn:ℂ)‖
theorem shifted_column(n:ℕ)(g:ℝ)(z:ℂ):column g (spine (n+1))-z •ket (spine (n+1))=
    ((d g:ℂ)-z) •ket (spine (n+1))+((up:ℂ) •ket (true::spine (n+1))+
    (dn:ℂ) •ket (spine (n+2)))+(dn:ℂ) •ket (spine n):=by
  rw [spine_column,sub_smul];abel
theorem shifted_norm(n:ℕ)(g:ℝ)(z:ℂ):‖column g (spine (n+1))-z •ket (spine (n+1))‖≤radius g z:=by
  rw [shifted_column];unfold radius
  refine (norm_add_le _ _).trans ?_
  apply add_le_of_le_sub_right
  have h:=norm_add_le (((d g:ℂ)-z) •ket (spine (n+1)))
    ((up:ℂ) •ket (true::spine (n+1))+(dn:ℂ) •ket (spine (n+2)))
  have h':=norm_add_le ((up:ℂ) •ket (true::spine (n+1))) ((dn:ℂ) •ket (spine (n+2)))
  simp only [norm_smul,ket_norm,mul_one] at h h' ⊢
  linarith
theorem no_compact_contains_spine{C:Set H}(hc:IsCompact C)(h:∀n:ℕ,ket (spine (n+1))∈C):False:=by
  let x(n:ℕ):H:=ket (spine (n+1))
  obtain ⟨_,_,s,hs,hc'⟩:=hc.tendsto_subseq (x:=x) h
  obtain ⟨N,hn⟩:=Metric.cauchySeq_iff.mp hc'.cauchySeq 1 zero_lt_one
  have e:=hn N le_rfl (N+1) (by omega)
  have hne:spine (s N+1)≠spine (s (N+1)+1):=by
    intro eq;exact (hs (show N<N+1 by omega)).ne (Nat.succ.inj (spine_injective eq))
  exact (not_lt_of_ge (ket_dist hne)) e
theorem no_compact_resolvent(g:ℝ)(z:ℂ)(R:H→L[ℂ]H)
    (h:∀f:Word→₀ℂ,R (vertex g f-z •synth f)=synth f):¬IsCompactOperator R:=by
  intro hc
  obtain ⟨C,hC,hh⟩:=hc.image_closedBall_subset_compact (radius g z)
  apply no_compact_contains_spine hC;intro n
  let p:=spine (n+1)
  have e:=h (Finsupp.single p 1);simp only [finite_vertex,finite_ket] at e
  apply hh;refine ⟨column g p-z •ket p,?_,e⟩
  rw [Metric.mem_closedBall,dist_zero_right];exact shifted_norm n g z
#print axioms shifted_norm
#print axioms no_compact_resolvent
end
end LQG.Canonical.ChangingSpinTree
