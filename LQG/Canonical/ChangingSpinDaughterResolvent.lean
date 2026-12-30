import LQG.Canonical.ChangingSpinSpineKernel

/-! Resolve a true off-spine source, rather than transplant a diagonal Green
function of an isolated forward subtree. The two neighboring minus edges,
the spin-dependent diagonal and the full plus transition are all retained. -/
namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open scoped InnerProductSpace

private def result (g c r:ℝ) (hr:0<r) (f:H):H:=Classical.choose (all_sources g c r hr f)
private theorem result_in (g c r:ℝ) (hr:0<r) (f:H):
    (result g c r hr f,spectralZ c r • result g c r hr f+f)∈G g:=
  Classical.choose_spec (all_sources g c r hr f)
def operator (g c r:ℝ) (hr:0<r) : H→ₗ[ℂ] H where
  toFun:=result g c r hr
  map_add' f h:=by
    apply unique g (by simp [spectralZ,hr.ne']) (result_in g c r hr (f+h))
    have d:=(G g).add_mem (result_in g c r hr f) (result_in g c r hr h)
    have e:spectralZ c r •(result g c r hr f+result g c r hr h)+(f+h)=
        (spectralZ c r •result g c r hr f+f)+(spectralZ c r •result g c r hr h+h):=by
      rw [smul_add];abel
    rw [e];exact d
  map_smul' a f:=by
    apply unique g (by simp [spectralZ,hr.ne']) (result_in g c r hr (a •f))
    have d:=(G g).smul_mem a (result_in g c r hr f)
    change (a •result g c r hr f,a •(spectralZ c r •result g c r hr f+f))∈G g at d
    simpa only [smul_add,smul_comm a (spectralZ c r),RingHom.id_apply] using d
theorem operator_sol (g c r:ℝ) (hr:0<r) (n:ℕ):
    operator g c r hr (ket (spine n))=sol g c r hr n:=rfl
theorem operator_graph (g c r:ℝ) (hr:0<r) (f:H):
    (operator g c r hr f,spectralZ c r •operator g c r hr f+f)∈G g:=result_in g c r hr f
theorem resolvent_column (g c r:ℝ) (hr:0<r) (p:Word):
    operator g c r hr (column g p)=ket p+spectralZ c r •operator g c r hr (ket p):=by
  let z:=spectralZ c r;let R:=operator g c r hr
  have h:(ket p,z •ket p+(column g p-z •ket p))∈G g:=by
    rw [show z •ket p+(column g p-z •ket p)=column g p by abel];exact graph_ket g p
  have e:=unique g (by simp [z,spectralZ,hr.ne']) (operator_graph g c r hr (column g p-z •ket p)) h
  rw [map_sub,map_smul] at e;exact sub_eq_iff_eq_add.mp e
/-- Predecessor resolvent ket; no predecessor at the bare graph. -/
def before (g c r:ℝ) (hr:0<r) : ℕ→H
  | 0=>0
  | n+1=>sol g c r hr n
theorem parent_resolvent (g c r:ℝ) (hr:0<r) (n:ℕ):
    operator g c r hr (parent (spine n))=(dn:ℂ) •before g c r hr n:=by
  cases n with
  | zero=>simp [parent,before]
  | succ n=>
    change operator g c r hr ((hop (spine n) false:ℂ) •ket (spine n))=(dn:ℂ) •sol g c r hr n
    rw [(spine_rates n g).2.2,map_smul,operator_sol]
def daughter (n:ℕ):Word:=true::spine n
theorem daughter_resolvent (g c r:ℝ) (hr:0<r) (n:ℕ):
    (up:ℂ) •operator g c r hr (ket (daughter n)) =
    ket (spine n)+(spectralZ c r-(d g:ℂ)) •sol g c r hr n-
    (dn:ℂ) •sol g c r hr (n+1)-(dn:ℂ) •before g c r hr n:=by
  have e:=resolvent_column g c r hr (spine n)
  rw [column,(spine_rates n g).1,(spine_rates n g).2.1,(spine_rates n g).2.2] at e
  simp only [map_add,map_smul,parent_resolvent,←spine_succ,operator_sol] at e
  dsimp only [daughter];rw [sub_smul];linear_combination (norm:=module) e
#print axioms resolvent_column
#print axioms daughter_resolvent
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
