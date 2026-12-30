import LQG.Canonical.ChangingSpinCavityResidual
/-! Algebraic Green reciprocity for each full finite word cone. This is
a transpose symmetry, deliberately without conjugation of z. It turns an
arbitrary approximate unit-source column defect into an exact formula
for the error of its bare diagonal response. -/
namespace LQG.Canonical.ConePencil
open Lean.Grind Std
open ConeHP
variable {K S:Type} [CommRing K]
theorem total_add {F:Type} [CommRing F] (m:Nat) (f g:V m→F) :
    total m (fun p=>f p+g p)=total m f+total m g := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [total,ih];grind
theorem total_sub {F:Type} [CommRing F] (m:Nat) (f g:V m→F) :
    total m (fun p=>f p-g p)=total m f-total m g := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [total,ih];grind
theorem total_zero {F:Type} [CommRing F] (m:Nat):total m (fun _=>(0:F))=0 := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [total,ih];grind
def pair (m:Nat) (f g:V m→K) : K := total m (fun p=>f p*g p)
theorem pair_comm (m:Nat) (f g:V m→K) : pair m f g=pair m g f :=
  congrArg (total m) (funext fun p=>CommSemiring.mul_comm (f p) (g p))
theorem pair_sub (m:Nat) (f h g:V m→K) :
    pair m (fun p=>f p-h p) g=pair m f g-pair m h g := by
  unfold pair
  rw [←total_sub]
  apply congrArg (total m);funext p;grind
theorem spike_pair (m:Nat) (b:K) (g:V m→K) : pair m (spike b) g=b*g .root := by
  cases m with
  | zero=>rfl
  | succ m=>simp only [pair,total,spike,Semiring.zero_mul,total_zero];grind
private theorem branch_pair (x:K) (m:Nat) (g f:V m→K):
    pair m (fun q=>f q-spike x q) g=pair m f g-x*g .root := by rw [pair_sub,spike_pair]

theorem transpose (next:S→Bool→S) (x:S→K) (a:S→Bool→K) (m:Nat) (s:S) (f g:V m→K) :
    pair m (pencil next x a m s f) g=pair m f (pencil next x a m s g) := by
  induction m generalizing s with
  | zero=>simp only [pair,total,pencil];grind
  | succ m ih=>
    let F:=fun b:Bool=>fun p:V m=>f (.child b p)
    let U:=fun b:Bool=>fun p:V m=>g (.child b p)
    let H:=fun b:Bool=>pencil next x a m (next s b)
    have inner (b:Bool): pair m (H b (F b)) (U b)=pair m (H b (U b)) (F b):=
      (ih (next s b) (F b) (U b)).trans (pair_comm m _ _)
    rw [pair_comm (m+1) f]
    change (x s*f .root-(a s true*F true .root+a s false*F false .root))*g .root+
      (pair m (fun p=>H true (F true) p-spike (a s true*f .root) p) (U true)+
       pair m (fun p=>H false (F false) p-spike (a s false*f .root) p) (U false))=
      (x s*g .root-(a s true*U true .root+a s false*U false .root))*f .root+
      (pair m (fun p=>H true (U true) p-spike (a s true*g .root) p) (F true)+
       pair m (fun p=>H false (U false) p-spike (a s false*g .root) p) (F false))
    simp only [branch_pair,inner];grind

theorem bare_error (next:S→Bool→S) (x:S→K) (a:S→Bool→K) (m:Nat) (s:S)
    (f trial res:V m→K) (hf:∀p,pencil next x a m s f p=spike 1 p)
    (hr:∀p,pencil next x a m s trial p=spike 1 p+res p):
    trial .root-f .root=pair m f res := by
  have e:=transpose next x a m s f trial
  rw [funext hf,funext hr,spike_pair,pair_comm m f] at e
  have t:pair m (fun p=>spike 1 p+res p) f=1*f .root+pair m f res:=by
    rw [pair_comm m f res,←spike_pair m 1 f]
    unfold pair
    simp only [Semiring.right_distrib,total_add]
  rw [t] at e;grind
#print axioms transpose
#print axioms bare_error
end LQG.Canonical.ConePencil
