import LQG.Canonical.ChangingSpinLayers
import LQG.Canonical.ChangingSpinSymmetry
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open Finset
open scoped InnerProductSpace
def parentValue(u:H):Word→ℂ
  | []=>0
  | b::p=>(hop p b:ℂ)*u p
theorem tree_row(g:ℝ)(u:H)(p:Word):inner ℂ (column g p) u=(diag g p:ℂ)*u p+
    ((hop p true:ℂ)*u (true::p)+(hop p false:ℂ)*u (false::p))+parentValue u p:=by
  rw [column];simp only [inner_add_left,inner_smul_left,Complex.conj_ofReal,ket_eval]
  congr 1;cases p with
  | nil=>simp only [parent,parentValue,inner_zero_left]
  | cons b p=>change inner ℂ ((hop p b:ℂ) •ket p) u=(hop p b:ℂ)*u p;rw [inner_smul_left,Complex.conj_ofReal,ket_eval]
def flow(u:H)(p:Word)(b:Bool):ℝ:=hop p b*(star (u p)*u (b::p)).im
def incoming(u:H):Word→ℝ
  | []=>0
  | b::p=>flow u p b
private theorem diag_im(w z:ℂ):(star w*(z*w)).im=z.im*‖w‖^2:=by
  have h:w*star w=Complex.ofReal (‖w‖^2):=by rw [Complex.ofReal_pow];simpa only [Complex.star_def] using Complex.mul_conj' w
  rw [show star w*(z*w)=z*(w*star w) by ring,h,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
private theorem factor_im(w v:ℂ)(c:ℝ):(star w*((c:ℂ)*v)).im=c*(star w*v).im:=by
  rw [show star w*((c:ℂ)*v)=(c:ℂ)*(star w*v) by ring,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
private theorem incoming_im(u:H)(p:Word):(star (u p)*parentValue u p).im= -incoming u p:=by
  cases p with
  | nil=>simp [parentValue,incoming]
  | cons b p=>
    change (star (u (b::p))*((hop p b:ℂ)*u p)).im= -(hop p b*(star (u p)*u (b::p)).im)
    rw [factor_im];simp only [Complex.star_def,Complex.mul_im,Complex.conj_im,Complex.conj_re];ring
theorem local_flow(g:ℝ)(z:ℂ)(u:H)(rows:∀p:Word,inner ℂ (column g p) u=z*u p)(p:Word):
    z.im*‖u p‖^2=flow u p false+flow u p true-incoming u p:=by
  have e:=rows p;rw [tree_row] at e
  have i:=congrArg (fun t:ℂ=>(star (u p)*t).im) e
  have diag:(star (u p)*((diag g p:ℂ)*u p)).im=0:=by rw [diag_im,Complex.ofReal_im,zero_mul]
  simp only [mul_add,Complex.add_im] at i
  rw [diag,factor_im,factor_im,incoming_im,diag_im] at i
  unfold flow;linarith only [i]
def outerFlow(u:H)(n:ℕ):ℝ:=∑p∈layer n,(flow u p false+flow u p true)
def prevFlow (u:H) : ℕ → ℝ
  | 0 => 0
  | n+1 => outerFlow u n
theorem incoming_layer(u:H)(n:ℕ):∑p∈layer n,incoming u p=prevFlow u n:=by
  cases n with
  | zero=>simp [layer,incoming,prevFlow]
  | succ n=>rw [layer_sum];rfl
theorem shell_flow(g:ℝ)(z:ℂ)(u:H)(rows:∀p:Word,inner ℂ (column g p) u=z*u p)(n:ℕ):
    z.im*layerMass u n=outerFlow u n-prevFlow u n:=by
  change z.im*(∑p∈layer n,‖u p‖^2)=_
  rw [Finset.mul_sum];simp_rw [local_flow g z u rows]
  rw [Finset.sum_sub_distrib,incoming_layer];rfl
theorem ball_flow(g:ℝ)(z:ℂ)(u:H)(rows:∀p:Word,inner ℂ (column g p) u=z*u p)(n:ℕ):
    z.im*(∑k∈range (n+1),layerMass u k)=outerFlow u n:=by
  induction n with
  | zero=>simpa [prevFlow] using shell_flow g z u rows 0
  | succ n ih=>rw [Finset.sum_range_succ,mul_add,ih,shell_flow g z u rows];change outerFlow u n+(outerFlow u (n+1)-outerFlow u n)=_;ring
#print axioms tree_row
#print axioms local_flow
#print axioms ball_flow
end
end LQG.Canonical.ChangingSpinTree
