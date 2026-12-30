import LQG.Canonical.ChangingSpinStieltjes
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open scoped InnerProductSpace
abbrev shiftI (r:ℝ):ℂ := (r:ℂ)*Complex.I
theorem source_im (g c r:ℝ){x f:H}(h:(x,spectralZ c r •x+f)∈G g):
    (inner ℂ f x).im=r*‖x‖^2:=by
  have e:=self_pair g h
  rw [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,
    ←inner_conj_symm (𝕜:=ℂ) x f] at e
  change (starRingEnd ℂ) (spectralZ c r)*(Complex.ofReal ‖x‖)^2+inner ℂ f x = spectralZ c r*(Complex.ofReal ‖x‖)^2+(starRingEnd ℂ) (inner ℂ f x) at e
  rw [←Complex.ofReal_pow] at e
  have i:=congrArg Complex.im e
  simp only [←Complex.ofReal_pow,spectralZ,Complex.add_im,Complex.mul_im,Complex.conj_im,
    Complex.conj_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,
    mul_zero,mul_one,add_zero,zero_add,zero_mul] at i
  linarith only [i]
theorem source_bound (g c r:ℝ){x f:H}(h:(x,spectralZ c r •x+f)∈G g):r*‖x‖≤‖f‖:=by
  have e:(r*‖x‖)*‖x‖ ≤ ‖f‖*‖x‖:=calc
    _ = (inner ℂ f x).im:=by rw [source_im g c r h];ring
    _ ≤ ‖inner ℂ f x‖:=Complex.im_le_norm _
    _ ≤ _:=norm_inner_le_norm _ _
  by_cases z:‖x‖=0
  · rw [z,mul_zero];exact norm_nonneg _
  exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))).mp e
/-- If (H−z)x=f and Hf=v, then (H−z)(f+i r x)=(H−c)f. -/
theorem transfer_source (g c r:ℝ){x f v:H}(hx:(x,spectralZ c r •x+f)∈G g)(hf:(f,v)∈G g):
    (f+shiftI r •x,spectralZ c r •(f+shiftI r •x)+(v-(c:ℂ) •f))∈G g:=by
  have b:=(G g).add_mem hf ((G g).smul_mem (shiftI r) hx)
  change (f+shiftI r •x,v+shiftI r •(spectralZ c r •x+f))∈G g at b
  have e:v+shiftI r •(spectralZ c r •x+f)=spectralZ c r •(f+shiftI r •x)+(v-(c:ℂ) •f):=by
    unfold spectralZ;module
  rwa [e] at b
theorem root_deficit (g c r:ℝ)(hr:0<r){u:H}(h:(u,spectralZ c r •u+ket [])∈G g):
    ‖ket []+shiftI r •u‖^2=1-r*(u []).im:=by
  have z:(u []).im=r*‖u‖^2:=by simpa only [ket_eval] using source_im g c r h
  have sn:‖shiftI r‖=r:=by simp [shiftI,norm_mul,Complex.norm_real,abs_of_pos hr]
  rw [norm_add_sq (𝕜:=ℂ),ket_norm,norm_smul,sn,inner_smul_right,ket_eval]
  change 1^2+2*((shiftI r)*(u [])).re+(r*‖u‖)^2=1-r*(u []).im
  simp only [shiftI,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,mul_one,sub_zero,zero_sub,add_zero]
  rw [z];ring
theorem graph_ket (g:ℝ)(p:Word):(ket p,column g p)∈G g:=by
  apply (G_spec g _).mpr;apply subset_closure
  refine ⟨Finsupp.single p 1,?_⟩;simp
#print axioms source_bound
#print axioms transfer_source
#print axioms root_deficit
end
end LQG.Canonical.ChangingSpinTree
