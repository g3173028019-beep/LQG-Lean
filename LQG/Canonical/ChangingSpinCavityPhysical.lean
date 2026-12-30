import LQG.Canonical.ChangingSpinCavityHP
import LQG.Canonical.ChangingSpinConeResponse
/-! Equality of the nonsingular two-real-number Schur recursion with the
ACTUAL finite graph operator's bare Green response. R is an ordered field;
K is its ambient complex amplitude ring equipped with a scalar embedding
and i²=−1. No assumed scalar spectral formula, determinant identity, or
invertibility of an unspecified infinite operator is used. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
open ConePencil
structure Lift (R K:Type) [CommRing R] [CommRing K] where
  f:R→K
  zero:f 0=0
  one:f 1=1
  add:∀a b,f (a+b)=f a+f b
  mul:∀a b,f (a*b)=f a*f b
  sub:∀a b,f (a-b)=f a-f b
  I:K
  ii:I*I= -1

variable {R K S:Type} [Field R] [CommRing K]
def value (C:Lift R K) (u:Point R):K:=C.f u.re-C.I*C.f u.loss
def upper (C:Lift R K) (x y:R):K:=C.f x+C.I*C.f y
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem upper_inverse (C:Lift R K) (x y:R) (hy:0<y):
    upper C x y*value C (invert x y)=1 := by
  obtain ⟨u,v⟩:=scalar_inverse x y hy
  have U:=congrArg C.f u
  have V:=congrArg C.f v
  simp only [C.add,C.mul,C.one] at U
  simp only [C.sub,C.mul,C.zero] at V
  have ii:=C.ii
  unfold upper value
  grind

private theorem assembly (C:Lift R K) (x y u v:R) (p q:Point R) :
    upper C (Xpart x u v p q) (Ypart y u v p q)=upper C x y-
      (C.f u*value C p+C.f v*value C q) := by
  simp only [upper,value,Xpart,Ypart,C.sub,C.add,C.mul]
  grind

abbrev diagonal (C:Lift R K) (shift:S→R) (r:R) : S→K :=
  fun s=>upper C (shift s) r

theorem certified (C:Lift R K) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (a:S→Bool→K) (sq:∀s b,a s b*a s b=C.f (w s b))
    (m:Nat) (s:S) :
    D next (diagonal C shift r) a m s*value C (green next shift w r m s)=N next (diagonal C shift r) a m s ∧
    ∃ inv:K,inv*D next (diagonal C shift r) a m s=1 := by
  induction m generalizing s with
  | zero =>
    have e:=upper_inverse C (shift s) r hr
    exact ⟨e,value C (invert (shift s) r),by rw [CommSemiring.mul_comm];exact e⟩
  | succ m ih =>
    let gp:=green next shift w r m (next s true)
    let gm:=green next shift w r m (next s false)
    let xu:=Xpart (shift s) (w s true) (w s false) gp gm
    let yu:=Ypart r (w s true) (w s false) gp gm
    let A:=D next (diagonal C shift r) a m (next s true)
    let B:=D next (diagonal C shift r) a m (next s false)
    obtain ⟨p,ia,ha⟩:=ih (next s true)
    obtain ⟨q,ib,hb⟩:=ih (next s false)
    change A*value C gp=_ at p
    change B*value C gm=_ at q
    change ia*A=1 at ha
    change ib*B=1 at hb
    have pu:=OrderedRing.mul_nonneg (hw s true) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s true)))
    have qu:=OrderedRing.mul_nonneg (hw s false) (Preorder.le_of_lt (loss_positive next shift w r hr hw m (next s false)))
    have pos:0<yu:=by dsimp only [yu,Ypart,gp,gm];grind
    have unit:=upper_inverse C xu yu pos
    have schur:D next (diagonal C shift r) a (m+1) s=A*B*upper C xu yu:=by
      rw [root_D,←p,←q,sq,sq]
      change upper C (shift s) r*(A*B)-(C.f (w s true)*(A*value C gp)*B+
        C.f (w s false)*(B*value C gm)*A) = A*B*upper C xu yu
      rw [show upper C xu yu=upper C (shift s) r-
        (C.f (w s true)*value C gp+C.f (w s false)*value C gm) from assembly ..]
      grind
    rw [schur,root_N]
    change A*B*upper C xu yu*value C (invert xu yu)=A*B ∧ ∃i:K,i*(A*B*upper C xu yu)=1
    constructor
    · rw [Semiring.mul_assoc,unit,Semiring.mul_one]
    · refine ⟨ia*ib*value C (invert xu yu),?_⟩
      calc
        _ = (ia*A)*(ib*B)*(upper C xu yu*value C (invert xu yu)) := by grind
        _ = _ := by rw [ha,hb,unit,Semiring.mul_one,Semiring.mul_one]

theorem actual_bare (C:Lift R K) (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (a:S→Bool→K) (sq:∀s b,a s b*a s b=C.f (w s b))
    (m:Nat) (s:S) :
    (∃f:V m→K,∀p,pencil next (diagonal C shift r) a m s f p=spike 1 p) ∧
    ∀f:V m→K,(∀p,pencil next (diagonal C shift r) a m s f p=spike 1 p) →
      f .root=value C (green next shift w r m s) := by
  obtain ⟨e,inv,hi⟩:=certified C next shift w r hr hw a sq m s
  constructor
  · exact ⟨_,unit_column next (diagonal C shift r) a m s inv hi⟩
  · intro f h
    rw [same_response next (diagonal C shift r) a m s inv hi 1 f h,
      Semiring.mul_one,←e,←Semiring.mul_assoc,hi,Semiring.one_mul]
#print axioms certified
#print axioms actual_bare
end LQG.Canonical.ConeHP
