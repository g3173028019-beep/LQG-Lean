import LQG.Canonical.ChangingSpinResolventEnergy
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace
def err(g c:ℝ):H:=column g []-(c:ℂ) •ket []
def remain(r:ℝ)(u:H):H:=ket []+shiftI r •u
theorem err_split(g c:ℝ):err g c=((d g-c:ℝ):ℂ) •ket []+((up:ℂ) •ket [true]+(dn:ℂ) •ket [false]):=by
  have rr:=spine_rates 0 g
  change diag g []=d g ∧ hop [] true=up ∧ hop [] false=dn at rr
  rw [err,column,parent,rr.1,rr.2.1,rr.2.2,add_zero,Complex.ofReal_sub,sub_smul];abel
theorem edge_var:up^2+dn^2=1/8:=by
  have a:dn^2=1/12:=by unfold dn;field_simp;nlinarith only [Real.sq_sqrt (by norm_num :(0:ℝ)≤3)]
  linarith only [rate_sq,a]
theorem actual_width(g c:ℝ):‖err g c‖^2=(d g-c)^2+1/8:=by
  rw [err_split]
  simp only [norm_add_sq (𝕜:=ℂ),inner_add_right,inner_smul_left,inner_smul_right,ket_inner,
    if_neg (by decide : ([]:Word)≠[true]),if_neg (by decide : ([]:Word)≠[false]),
    if_neg (by decide : ([true]:Word)≠[false]),mul_zero,add_zero,zero_add,map_zero,norm_smul,ket_norm,
    mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linarith only [edge_var]
theorem graph_err(g c:ℝ):∃v:H,(err g c,v)∈G g:=by
  let k:ℂ:=((d g-c:ℝ):ℂ)
  have b:=(G g).add_mem ((G g).smul_mem k (graph_ket g []))
    ((G g).add_mem ((G g).smul_mem (up:ℂ) (graph_ket g [true])) ((G g).smul_mem (dn:ℂ) (graph_ket g [false])))
  refine ⟨k •column g []+((up:ℂ) •column g [true]+(dn:ℂ) •column g [false]),?_⟩;rw [err_split];exact b
theorem width_upper(g c r:ℝ){u:H}(h:(u,spectralZ c r •u+ket [])∈G g):r*‖remain r u‖≤‖err g c‖:=
  source_bound g c r (transfer_source g c r h (graph_ket g []))
theorem width_lower(g c r:ℝ)(hr:0<r){u v:H}(hu:(u,spectralZ c r •u+ket [])∈G g)(hv:(err g c,v)∈G g):
    ‖err g c‖≤r*‖remain r u‖+‖v-(c:ℂ) •err g c‖/r:=by
  have h:=(transfer_source g c r hu (graph_ket g []));change (remain r u,spectralZ c r •remain r u+err g c)∈G g at h
  have s:=source_bound g c r (transfer_source g c r h hv)
  have b:‖err g c+shiftI r •remain r u‖≤‖v-(c:ℂ) •err g c‖/r:= (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using s)
  have t:=norm_sub_le (err g c+shiftI r •remain r u) (shiftI r •remain r u)
  rw [add_sub_cancel_right,norm_smul] at t
  have sn:‖shiftI r‖=r:=by simp [shiftI,norm_mul,Complex.norm_real,abs_of_pos hr]
  rw [sn] at t;linarith only [b,t]
#print axioms actual_width
#print axioms width_lower
end
end LQG.Canonical.ChangingSpinTree
