import LQG.Canonical.ChangingSpinUpperResolvent
import LQG.Canonical.ChangingSpinWeyl
namespace LQG.Canonical.ChangingSpinTree.SpineGreen
noncomputable section
open Filter Set
open scoped InnerProductSpace Topology
theorem forward (g:ℝ){x y:H}(h:(x,y)∈G g):(S x,S y+Z x)∈G g:=by
 let U:H→L[ℂ]H:=S.toContinuousLinearMap
 have maps : ∀p∈graph g,(U p.1,U p.2-(-Z) p.1)∈graph g:=by
   rintro _ ⟨f,rfl⟩
   change (S (synth f),S (vertex g f)-(-(Z (synth f))))∈graph g
   rw [sub_neg_eq_add]
   exact ⟨shiftCore f,Prod.ext (synth_shift f) (commutator g f)⟩
 have B:=closure_transport (graph g) U (-Z) maps (x,y) ((G_spec g (x,y)).mp h)
 change (U x,U y-(-(Z x)))∈closure (graph g) at B
 rw [sub_neg_eq_add] at B
 exact (G_spec g (U x,U y+Z x)).mpr B
theorem unique (g:ℝ){z:ℂ}(hz:z.im≠0){x y f:H}(hx:(x,z •x+f)∈G g)(hy:(y,z •y+f)∈G g):x=y:=by
 have h:(x-y,(z •x+f)-(z •y+f))∈G g:=(G g).sub_mem hx hy
 have e:(z •x+f)-(z •y+f)=z •(x-y):=by rw [smul_sub];abel
 rw [e] at h;exact sub_eq_zero.mp (nonreal_kernel g hz h)
theorem shifted_root (x:H):S x []=0:=by
 have e:=S.toContinuousLinearMap.adjoint_inner_left x (ket [])
 change inner ℂ (back (ket [])) x=inner ℂ (ket []) (S x) at e
 rw [back_root,inner_zero_left,ket_eval] at e;exact e.symm
theorem shifted_at (x:H)(p:Word):S x (step p)=x p:=by
 rw [←ket_eval (step p),←S_ket,S.inner_map_map,ket_eval]
def sol (g c r:ℝ)(hr:0<r)(n:ℕ):H:=Classical.choose (all_sources g c r hr (ket (spine n)))
theorem solves (g c r:ℝ)(hr:0<r)(n:ℕ):(sol g c r hr n,spectralZ c r •sol g c r hr n+ket (spine n))∈G g:=Classical.choose_spec (all_sources g c r hr _)
theorem next (g c r:ℝ)(hr:0<r)(n:ℕ):sol g c r hr (n+1)=S (sol g c r hr n)-((sol g c r hr n []*(dn:ℂ)) •sol g c r hr 0):=by
 let z:=spectralZ c r;let u:=sol g c r hr n;let v:=sol g c r hr 0;let k:=u []*(dn:ℂ)
 have A:=forward g (solves g c r hr n)
 have hv:(v,z •v+ket [])∈G g:=solves g c r hr 0
 have M: (S u-k •v,(S (z •u+ket (spine n))+Z u)-k •(z •v+ket []))∈G g:=(G g).sub_mem A ((G g).smul_mem k hv)
 have E:(S (z •u+ket (spine n))+Z u)-k •(z •v+ket [])=z •(S u-k •v)+ket (spine (n+1)):=by
   rw [map_add,map_smul,S_ket,spine_step,Z_apply];dsimp [k];module
 rw [E] at M
 exact unique g (by simp [z,spectralZ,hr.ne']) (solves g c r hr (n+1)) M
#print axioms forward
#print axioms next
end
end LQG.Canonical.ChangingSpinTree.SpineGreen
