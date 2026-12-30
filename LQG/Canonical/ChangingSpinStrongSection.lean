import LQG.Canonical.ChangingSpinSectionGreen
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Filter Metric
open scoped Topology
theorem principal_resolvent(g c r:ℝ)(hr:0<r)(f u:H)(hu:(u,spectralZ c r •u+f)∈G g):
    Tendsto (fun s:Finset Word=>finiteGreen g s (spectralZ c r) f) atTop (𝓝 u):=by
  let z:=spectralZ c r
  let L:=1+(1+‖z‖)/r
  have hL:0<L:=by dsimp [L];positivity
  apply Metric.tendsto_nhds.mpr;intro ε hε
  let δ:=ε/L
  have hδ:0<δ:=div_pos hε hL
  obtain ⟨_,⟨w,rfl⟩,hw⟩:=Metric.mem_closure_iff.mp ((G_spec g _).mp hu) δ hδ
  rw [Prod.dist_eq,max_lt_iff] at hw
  let x:=synth w;let y:=vertex g w
  have hx:‖u-x‖<δ:=by simpa only [dist_eq_norm] using hw.1
  have hy:‖(z •u+f)-y‖<δ:=by simpa only [dist_eq_norm] using hw.2
  filter_upwards [section_core g w] with s hs
  let a:=finiteGreen g s z f;let A:=sectionH g s
  have eq:A a=z •a+f:=finite_eq g c r hr s f
  have eqx:A x=y:=hs
  have residual:A (a-x)-z •(a-x)=((z •u+f)-y)-z •(u-x):=by rw [map_sub,eq,eqx,smul_sub,smul_sub];abel
  have b:=finite_lower g c r s (a-x)
  change r*‖a-x‖≤‖A (a-x)-z •(a-x)‖ at b
  rw [residual] at b
  have N:=norm_sub_le ((z •u+f)-y) (z •(u-x))
  rw [norm_smul] at N
  have hax:‖a-x‖≤(δ+‖z‖*δ)/r:=by
    apply (le_div_iff₀ hr).mpr;rw [mul_comm];exact b.trans (N.trans (add_le_add hy.le (mul_le_mul_of_nonneg_left hx.le (norm_nonneg _))))
  change dist a u<ε
  calc
    _ ≤ dist a x+dist x u:=dist_triangle _ _ _
    _ < (δ+‖z‖*δ)/r+δ:=add_lt_add_of_le_of_lt (by simpa only [dist_eq_norm] using hax) (by rw [dist_comm,dist_eq_norm];exact hx)
    _ = δ*L:=by dsimp [L];ring
    _ = ε:=div_mul_cancel₀ _ hL.ne'
theorem all_principal_limits(g c r:ℝ)(hr:0<r)(f:H):∃u:H,(u,spectralZ c r •u+f)∈G g ∧ Tendsto (fun s:Finset Word=>finiteGreen g s (spectralZ c r) f) atTop (𝓝 u):=by
  obtain ⟨u,h⟩:=all_sources g c r hr f;exact ⟨u,h,principal_resolvent g c r hr f u h⟩
#print axioms all_principal_limits
end
end LQG.Canonical.ChangingSpinTree
