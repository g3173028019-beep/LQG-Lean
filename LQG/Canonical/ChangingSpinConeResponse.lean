import LQG.Canonical.ChangingSpinConePencil
/-! Converse to the explicit Green column: every source solution has
the same root amplitude times the complete denominator. This is exact
even if an isolated child cone is singular. -/
namespace LQG.Canonical.ConePencil
open Lean.Grind
variable {K S:Type} [CommRing K] (next:S→Bool→S) (x:S→K) (a:S→Bool→K)

theorem forced_root (m:Nat) (s:S) (b0:K) (f:V m→K)
    (h:∀p,pencil next x a m s f p=spike b0 p) :
    D next x a m s*f .root=N next x a m s*b0 := by
  induction m generalizing s b0 with
  | zero =>
    have e:=h .root;change x s*f .root=b0 at e
    change x s*f .root=1*b0;rw [e,Semiring.one_mul]
  | succ m ih =>
    have src (b:Bool) (q:V m) : pencil next x a m (next s b) (fun w=>f (.child b w)) q =
        spike (a s b*f .root) q := by
      have e:=h (.child b q)
      change _-_=0 at e
      grind
    have top:=h .root
    change x s*f .root-(a s true*f (.child true .root)+a s false*f (.child false .root))=b0 at top
    let U:=D next x a m (next s true)
    let Vv:=D next x a m (next s false)
    let nu:=N next x a m (next s true)
    let nv:=N next x a m (next s false)
    have l:=ih (next s true) _ _ (src true)
    have r:=ih (next s false) _ _ (src false)
    change U*f (.child true .root)=nu*(a s true*f .root) at l
    change Vv*f (.child false .root)=nv*(a s false*f .root) at r
    change (x s*(U*Vv)-((a s true*a s true)*nu*Vv+(a s false*a s false)*nv*U))*f .root=U*Vv*b0
    calc
      _ = U*Vv*(x s*f .root) -
          (a s true*Vv*(nu*(a s true*f .root))+a s false*U*(nv*(a s false*f .root))) := by grind
      _ = U*Vv*(x s*f .root) -
          (a s true*Vv*(U*f (.child true .root))+a s false*U*(Vv*f (.child false .root))) := by rw [l,r]
      _ = U*Vv*(x s*f .root-(a s true*f (.child true .root)+a s false*f (.child false .root))) := by grind
      _ = _ := by rw [top]

theorem same_response (m:Nat) (s:S) (inv:K) (hInv:inv*D next x a m s=1) (b0:K)
    (f:V m→K) (h:∀p,pencil next x a m s f p=spike b0 p) :
    f .root=inv*(N next x a m s*b0) := by
  rw [←forced_root next x a m s b0 f h,←Semiring.mul_assoc,hInv,Semiring.one_mul]
#print axioms forced_root
#print axioms same_response
end LQG.Canonical.ConePencil
