import LQG.Canonical.ChangingSpinBulkImaginary
import LQG.Canonical.ChangingSpinTraceDiagonal
/-! The back edge changes the bulk comparison law: on the original
ray it leads to the degree-three regular-tree diagonal, not the
semicircle forward-root law. This leaf verifies the stationary branch
and the stable affine propagation error for the true parent attachment. -/
namespace LQG.Canonical.BulkSpin
open Lean.Grind Std ConeHP
variable {K R:Type}[CommRing K][Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def half (R:Type)[Field R]:R:=(2:R)⁻¹
def interior (L:Lift R K)(v:R):K:=branch L (2*v*(2+v^2)⁻¹)
theorem interior_value(L:Lift R K)(N:Magnitude K R)(embed:∀r:R,0≤r→N.norm (L.f r)=r)(v:R)(vp:0<v)(small:4*v≤1):
    let M:=branch L v;let U:=interior L v
    U=M+L.f (half R)*M^2*U ∧ N.norm U≤(v⁻¹-v)⁻¹:=by
  let B:=half R;let b:=2*v*(2+v^2)⁻¹
  have d:0<2+v^2:=by have p:0≤v^2:=OrderedRing.sq_nonneg;grind
  have d2:0<(2:R):=by grind
  have e:=Field.mul_inv_cancel (Preorder.ne_of_gt d)
  have two:2*B=1:=Field.mul_inv_cancel (Preorder.ne_of_gt d2)
  have a0:0≤(2+v^2)⁻¹:=Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr d)
  have b0:0≤b:=OrderedRing.mul_nonneg (by grind) a0
  have e1:=congrArg (fun a:R=>2*v*a) e;have e2:=congrArg (fun a:R=>b*v^2*a) two
  have q:b=v-B*v^2*b:=by dsimp only [b] at *;grind
  have nn:=OrderedRing.mul_nonneg (show 0≤B from Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr d2))
    (OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=v)) b0)
  have bsmall:b≤v:=by grind
  obtain ⟨_,_,_,c⟩:=branch_value L N embed v vp small
  have vb:N.norm (branch L v)=v:=by dsimp only [branch];rw [N.neg,N.product,norm_i L N embed,embed _ (Preorder.le_of_lt vp)];grind
  have ub:N.norm (interior L v)=b:=by change N.norm (branch L b)=b;dsimp only [branch];rw [N.neg,N.product,norm_i L N embed,embed _ b0];grind
  constructor
  · change -(L.I*L.f b)= -(L.I*L.f v)+L.f B*(-(L.I*L.f v))^2*(-(L.I*L.f b))
    have square:((-(L.I*L.f v))^2:K)= -((L.f v)^2:K):=by
      calc
        _=(L.I*L.I)*(L.f v)^2:=by grind
        _=_:=by rw [L.ii];grind
    rw [square]
    calc
      -(L.I*L.f b)= -(L.I*(L.f v-L.f B*((L.f v)^2)*L.f b)):=by
        apply congrArg Neg.neg;apply congrArg (fun a:K=>L.I*a)
        change L.f b=_;calc
          L.f b=L.f (v-B*v^2*b):=congrArg L.f q
          _=L.f v-L.f B*(L.f v*L.f v)*L.f b:=by
            rw [L.sub v _,L.mul (B*v^2) b,L.mul B (v^2),show v^2=v*v by grind,L.mul v v]
          _=_:=by grind
      _=_:=by grind
  · rw [ub];rw [vb] at c;exact Std.le_trans bsmall c

private theorem prodB(N:Magnitude K R)(a b:K)(x y:R)(u:N.norm a≤x)(v:N.norm b≤y):N.norm (a*b)≤x*y:=by
  rw [N.product];exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right u (N.nn b))
    (OrderedRing.mul_le_mul_of_nonneg_left v (Std.le_trans (N.nn a) u))

theorem attach_bound(N:Magnitude K R)(F m w β P U:K)(h B D:R)
    (fp:N.norm F≤h)(mc:N.norm m≤h)(uc:N.norm U≤h)(wc:N.norm w≤4)
    (fd:N.norm (F-m)≤B)(wd:N.norm (w-β)≤D)(stat:U=m+β*m^2*U):
    N.norm ((F+w*F^2*P)-U)≤(1+8*h^2)*B+D*h^3+4*h^2*N.norm (P-U):=by
  let a:=F-m;let e:=w*a*(F+m)*U;let t:=(w-β)*m^2*U;let p:=w*F^2*(P-U)
  have eq:(F+w*F^2*P)-U=(a+e)+(t+p):=by dsimp only [a,e,t,p];grind
  have add:N.norm (F+m)≤2*h:=by have n:=N.triangle F m;grind
  have er:=prodB N _ _ _ _ (prodB N _ _ _ _ (prodB N _ _ _ _ wc fd) add) uc
  have ms:N.norm (m^2)≤h*h:=by rw [show m^2=m*m by grind];exact prodB N _ _ _ _ mc mc
  have fs:N.norm (F^2)≤h*h:=by rw [show F^2=F*F by grind];exact prodB N _ _ _ _ fp fp
  have wt:=prodB N _ _ _ _ (prodB N _ _ _ _ wd ms) uc
  have old:=prodB N _ _ _ _ (prodB N _ _ _ _ wc fs) (Std.le_refl (N.norm (P-U)))
  have l:=N.triangle a e;have r:=N.triangle t p;have c:=N.triangle (a+e) (t+p)
  rw [eq];dsimp only [a,e,t,p] at *;grind
#print axioms interior_value
#print axioms attach_bound
end LQG.Canonical.BulkSpin
