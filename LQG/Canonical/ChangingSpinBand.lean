import LQG.Canonical.ChangingSpinMoments
import LQG.Canonical.ChangingSpinWeak
/-! A graph-changing essential-band witness retaining the Lorentzian
diagonal. A spectral projection onto [d−w,d+w] of any self-adjoint
realization must obey w‖(1−P)ψ‖ ≤ ‖(H−d)ψ‖ on the finite core; for
w>√(5/24) no compact detector obeys it. This variational conclusion
does not assume absolutely continuous spectrum. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Topology
def spread:ℝ:=Real.sqrt (5/24)
theorem spread_nonneg:0≤spread:=Real.sqrt_nonneg _
theorem spread_norm(n:ℕ)(g:ℝ):‖column g (spine (n+1))-(d g:ℂ) •ket (spine (n+1))‖=spread:=by
  have e:=shifted_variance n g (d g)
  rw [sub_self,norm_zero,zero_pow (by decide:2≠0),zero_add] at e
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt e)
theorem essential_band(g w:ℝ)(hw:spread<w)(P:H→L[ℂ]H)
    (filter_bound:∀f:Word→₀ℂ,w*‖synth f-P (synth f)‖≤‖vertex g f-(d g:ℂ) •synth f‖):
    ¬IsCompactOperator P:=by
  intro compact
  have wp:0<w:=spread_nonneg.trans_lt hw
  have inj:Function.Injective (fun n:ℕ=>spine (n+1)):=fun _ _ h=>Nat.succ.inj (spine_injective h)
  obtain ⟨n,hn⟩:=compact_small P compact (fun n=>ket (spine (n+1))) 1
    (fun n=>(ket_norm _).le) (weak_words _ inj) (show 0<(w-spread)/w by positivity)
  have bound:=filter_bound (Finsupp.single (spine (n+1)) 1)
  rw [finite_vertex,finite_ket,spread_norm] at bound
  have tr:=norm_sub_le (ket (spine (n+1))-P (ket (spine (n+1)))) (-P (ket (spine (n+1))))
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,ket_norm] at tr
  have small:‖P (ket (spine (n+1)))‖*w<w-spread:=(lt_div_iff₀ wp).mp hn
  nlinarith only [bound,small,mul_le_mul_of_nonneg_left tr wp.le]
theorem positive_window {g w:ℝ}(hw:spread<w)(hpos:w<d g)(P:H→L[ℂ]H)
    (bound:∀f:Word→₀ℂ,w*‖synth f-P (synth f)‖≤‖vertex g f-(d g:ℂ) •synth f‖):
    0<d g-w ∧ ¬IsCompactOperator P:=⟨sub_pos.mpr hpos,essential_band g w hw P bound⟩
#print axioms spread_norm
#print axioms essential_band
#print axioms positive_window
end
end LQG.Canonical.ChangingSpinTree
