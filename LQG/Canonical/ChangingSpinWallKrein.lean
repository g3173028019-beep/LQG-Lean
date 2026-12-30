import LQG.Canonical.ChangingSpinWallOperator
/-! Full resolvent update for an *arbitrary source* on the ordered-word
cone, not merely the bare diagonal observable. Because both off-root
subtrees agree, root scaling turns the actual changing-spin wall into a
rank-one change of the pencil. No summing over words with identical spin. -/
namespace LQG.Canonical.WallTransfer
open Lean.Grind Std
variable {K:Type} [CommRing K]

theorem scale_cancel (i:K)(hi:4*i=1)(f:Word→K):rootScale 4 (rootScale i f)=f:=by
  funext w;cases w <;>simp only [rootScale]
  rw [←Semiring.mul_assoc,hi,Semiring.one_mul]

theorem left_scale_cancel (i:K)(hi:4*i=1)(f:Word→K):rootScale i (rootScale 4 f)=f:=by
  funext w;cases w <;>simp only [rootScale];grind

theorem pencil_scale_root (d:Nat→K)(a:Nat→Bool→K)(edge:∀b,a 2 b=4*a 1 b)
    (z i:K)(hi:4*i=1)(u:Word→K)(w:Word):
    pencil d a 2 z (rootScale i u) w=rootScale 4 (pencil d a 1 z u) w+
      spike (i*(16*d 1-d 2-15*z)*u []) w:=by
  have h:=root_congruence d a edge (rootScale i u) w
  rw [scale_cancel i hi] at h
  cases w with
  | nil=>
    simp only [spike,rootScale] at h ⊢
    unfold pencil
    rw [h]
    simp only [rootScale]
    have e:=congrArg (fun t:K=>4*z*u []*t) hi
    have k:=congrArg (fun t:K=>4*d 1*u []*t) hi
    grind
  | cons b q=>simp only [spike,rootScale] at h ⊢;simp only [pencil,rootScale];grind

private theorem pencil_sub (d:Nat→K)(a:Nat→Bool→K)(z k:K)(v u:Word→K)(w:Word):
    pencil d a 1 z (fun q=>v q-k*u q) w=pencil d a 1 z v w-k*pencil d a 1 z u w:=by
  cases w <;>simp only [pencil,H,HistoryPower.row,HistoryPower.incoming] <;>grind

/-- Let u=R₁ e₀, v=R₁ T f, where T scales the root by 1/4.
Then R₂ f=T(v−κu), κ=(16d₁−d₂−15z)v₀/(16+(16d₁−d₂−15z)u₀).
This constructs the full solution without postulating R₂. -/
theorem arbitrary_source (d:Nat→K)(a:Nat→Bool→K)(edge:∀b,a 2 b=4*a 1 b)
    (z i k:K)(hi:4*i=1)(f u v:Word→K)
    (bare:∀q,pencil d a 1 z u q=spike 1 q)
    (input:∀q,pencil d a 1 z v q=rootScale i f q)
    (coefficient:(16+(16*d 1-d 2-15*z)*u [])*k=(16*d 1-d 2-15*z)*v [])(w:Word):
    pencil d a 2 z (rootScale i (fun q=>v q-k*u q)) w=f w:=by
  rw [pencil_scale_root d a edge z i hi]
  cases w with
  | nil=>
    simp only [spike,rootScale,pencil_sub,input,bare]
    have h:=congrArg (fun t:K=>i*t) coefficient
    have e:=congrArg (fun t:K=>4*k*t) hi
    have e':=congrArg (fun t:K=>f []*t) hi
    grind
  | cons b p=>
    simp only [spike,rootScale,pencil_sub,input,bare];grind

/-- Uniqueness on an actual class E (e.g. ℓ²), using only uniqueness
for the original cone inside that class and invariance under root
scaling and scalar multiples. In particular it makes no false claim
about uniqueness of generalized pointwise eigenfunctions. -/
theorem no_homogeneous (d:Nat→K)(a:Nat→Bool→K)(edge:∀b,a 2 b=4*a 1 b)
    (z i j:K)(hi:4*i=1)(E:(Word→K)→Prop)(u f:Word→K)(hu:E u)(hf:E f)
    (scaleE:∀v,E v→E (rootScale 4 v))(mulE:∀c v,E v→E (fun w=>c*v w))
    (uniq:∀v w,E v→E w→(∀p,pencil d a 1 z v p=pencil d a 1 z w p)→v=w)
    (bare:∀q,pencil d a 1 z u q=spike 1 q)
    (inv:j*(16+(16*d 1-d 2-15*z)*u [])=1)
    (kernel:∀p,pencil d a 2 z f p=0):f=fun _=>0:=by
  let v:=rootScale 4 f
  let A:=16*d 1-d 2-15*z
  let k:K:= -(i*i*A*v [])
  have T:rootScale i v=f:=left_scale_cancel i hi f
  have eq(p:Word):pencil d a 1 z v p=spike k p:=by
    have h:=pencil_scale_root d a edge z i hi v p
    rw [T,kernel] at h
    cases p with
    | nil=>
      simp only [rootScale,spike] at h ⊢
      have t:=congrArg (fun a:K=>i*a) h
      have m:=congrArg (fun t:K=>pencil d a 1 z v []*t) hi
      dsimp only [k,A];grind
    | cons b p=>simp only [rootScale,spike] at h ⊢;grind
  have scale(w:Word):pencil d a 1 z (fun q=>k*u q) w=k*pencil d a 1 z u w:=by
    cases w <;>simp only [pencil,H,HistoryPower.row,HistoryPower.incoming] <;>grind
  have vu:v=fun q=>k*u q:=by
    apply uniq v _ (scaleE f hf) (mulE k u hu)
    intro w;rw [eq,scale,bare];cases w <;>simp only [spike] <;>grind
  have v0:v []=k*u []:=congrFun vu []
  have k0:k=0:=by
    have ik:=congrArg (fun t:K=>i*k*t) hi
    have ii:=congrArg (fun t:K=>t*t) hi
    have c: (16+A*u [])*k=0:=by
      have h: k= -(i*i*A*v []):=rfl
      rw [v0] at h
      have eq:=congrArg (fun t:K=>16*t) h
      have fac:=congrArg (fun t:K=>t*(A*(k*u []))) ii
      grind
    have v:=congrArg (fun t:K=>j*t) c
    change j*(16+A*u [])=1 at inv
    rw [←Semiring.mul_assoc,inv,Semiring.one_mul,Semiring.mul_zero] at v;exact v
  funext p
  have q:=congrFun T p
  have h(w:Word):v w=0:=by rw [vu,k0];grind
  cases p <;>simp only [rootScale,h,Semiring.mul_zero] at q <;>exact q.symm

#print axioms arbitrary_source
#print axioms no_homogeneous
end LQG.Canonical.WallTransfer
