import LQG.Canonical.ChangingSpinBackward
import LQG.Canonical.ChangingSpinGraphDomain
import LQG.Canonical.ChangingSpinWeak
/-! Exact diagonal Green-function bound and spine profile. Any nonreal
resolvent solution driven by the bare graph is an eigenvector of the
unilateral *backward* shift: its amplitude on the infinite refinement
spine is geometric. These are statements about the true graph closure,
not a finite-depth continued fraction or a spectral fit. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Topology
open scoped InnerProductSpace
theorem back_root:back (ket [])=0:=by
  apply lp.ext;funext p;change back (ket []) p=0
  rw [back_eval,ket_coeff,if_neg (by intro e;have l:=congrArg List.length e;simp [step] at l)]
def ratio(x:H):ℂ:=-(x []*(dn:ℂ))
theorem back_weyl(g:ℝ){z:ℂ}(hz:z.im≠0){x:H}
    (h:(x,z •x+ket [])∈G g):back x=ratio x •x:=by
  let k:ℂ:=x []*(dn:ℂ)
  have b:=(G_spec g _).mpr (graph_back g ((G_spec g _).mp h))
  rw [map_add,map_smul,back_root,add_zero,Z_apply,smul_smul] at b
  have m:=(G g).add_mem b ((G g).smul_mem k h)
  change (back x+k •x,z •back x-k •ket []+k •(z •x+ket []))∈G g at m
  have r:z •back x-k •ket []+k •(z •x+ket [])=z •(back x+k •x):=by module
  rw [r] at m
  have n:=nonreal_kernel g hz m
  change back x=(-k) •x
  rw [neg_smul];exact eq_neg_of_add_eq_zero_left n
theorem spine_step(n:ℕ):step (spine n)=spine (n+1):=by
  induction n with
  | zero=>rfl
  | succ n ih=>change false::step (spine n)=false::spine (n+1);rw [ih]
theorem resolvent_profile(g:ℝ){z:ℂ}(hz:z.im≠0){x:H}
    (h:(x,z •x+ket [])∈G g)(n:ℕ):x (spine n)=ratio x^n*x []:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have e:=congrArg (fun y:H=>y (spine n)) (back_weyl g hz h)
    change back x (spine n)=ratio x*x (spine n) at e
    rw [back_eval,spine_step,ih] at e;rw [e,pow_succ];ring
theorem disk(g:ℝ){z:ℂ}(hz:z.im≠0){x:H}(h:(x,z •x+ket [])∈G g):dn*‖x []‖<1:=by
  by_cases hx:x []=0
  · simp [hx]
  have t:=coeff_vanish spine spine_injective x
  have e:(fun n=>x (spine n))=fun n=>ratio x^n*x []:=funext (resolvent_profile g hz h)
  rw [e] at t
  have k:=t.mul_const (x [])⁻¹
  simp only [mul_assoc,mul_inv_cancel₀ hx,mul_one,zero_mul] at k
  have d':=tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp k
  simpa only [ratio,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤dn by unfold dn;positivity),mul_comm] using d'
#print axioms back_weyl
#print axioms resolvent_profile
#print axioms disk
end
end LQG.Canonical.ChangingSpinTree
