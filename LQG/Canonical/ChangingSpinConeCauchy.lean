import LQG.Canonical.ChangingSpinConeReciprocity
/-! Complex Cauchy–Schwarz for the *unconjugated* resolvent reciprocity
pair on the full finite graph. Proof adds nonnegative exterior-product
squares over pairs of distinct or identical graph vertices; no missing
phase, square-root or assumed Hilbert inequality in the scalar certificate. -/
namespace LQG.Canonical.ConePencil
open Lean.Grind Std
open ConeHP
structure Cart (R:Type) where
  re:R
  im:R
variable {R K:Type} [Field R] [CommRing K]
def mag (p:Cart R):R:=p.re^2+p.im^2
def rp (u v:Cart R):R:=u.re*v.re-u.im*v.im
def ip (u v:Cart R):R:=u.re*v.im+u.im*v.re

structure Chart (K R:Type) [CommRing K] [Field R] where
  coord:K→Cart R
  zr:(coord 0).re=0
  zi:(coord 0).im=0
  ar:∀a b,(coord (a+b)).re=(coord a).re+(coord b).re
  ai:∀a b,(coord (a+b)).im=(coord a).im+(coord b).im
  mr:∀a b,(coord (a*b)).re=rp (coord a) (coord b)
  mi:∀a b,(coord (a*b)).im=ip (coord a) (coord b)

abbrev absSq (C:Chart K R) (z:K):R:=mag (C.coord z)
theorem sq_mul (C:Chart K R) (a b:K):absSq C (a*b)=absSq C a*absSq C b := by
  simp only [absSq,mag,C.mr,C.mi,ip,rp];grind
theorem sq_zero (C:Chart K R):absSq C 0=0 := by simp only [absSq,mag,C.zr,C.zi];grind
theorem sq_neg (C:Chart K R) (z:K):absSq C (-z)=absSq C z := by
  have H:-z+z=0:=Ring.neg_add_cancel z
  have r:=congrArg (fun k=>(C.coord k).re) H
  have i:=congrArg (fun k=>(C.coord k).im) H
  simp only [C.ar,C.zr] at r; simp only [C.ai,C.zi] at i
  unfold absSq mag;grind

theorem total_coord (C:Chart K R) (m:Nat) (f:V m→K):
    (C.coord (total m f)).re=total m (fun p=>(C.coord (f p)).re) ∧
    (C.coord (total m f)).im=total m (fun p=>(C.coord (f p)).im) := by
  induction m with
  | zero=>exact ⟨rfl,rfl⟩
  | succ m ih=>simp only [total,C.ar,C.ai,(ih _).1,(ih _).2];trivial
theorem total_right (m:Nat) (u:R) (f:V m→R):
    total m (fun p=>f p*u)=total m f*u := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [total,ih];grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem total_mono (m:Nat) (f g:V m→R) (h:∀p,f p≤g p):total m f≤total m g := by
  induction m with
  | zero=>exact h .root
  | succ m ih=>
    have a:=ih _ _ (fun q=>h (.child true q))
    have b:=ih _ _ (fun q=>h (.child false q))
    have c:=h .root
    simp only [total];grind

private theorem localGram (x y v w:Cart R):
    2*(rp x v*rp y w+ip x v*ip y w)≤mag x*mag w+mag v*mag y := by
  have re:=OrderedRing.sq_nonneg (a:=x.re*w.re+x.im*w.im-y.re*v.re-y.im*v.im)
  have im:=OrderedRing.sq_nonneg (a:=x.im*w.re-x.re*w.im-y.im*v.re+y.re*v.im)
  unfold mag rp ip;grind

theorem cs (C:Chart K R) (m:Nat) (f g:V m→K) :
    absSq C (pair m f g) ≤ total m (fun p=>absSq C (f p))*total m (fun p=>absSq C (g p)) := by
  let U:=fun p=>C.coord (f p)
  let W:=fun p=>C.coord (g p)
  let ar:=fun p=>rp (U p) (W p)
  let ai:=fun p=>ip (U p) (W p)
  let A:=fun p=>mag (U p)
  let B:=fun p=>mag (W p)
  have localBound (i j:V m) :
     2*(ar i*ar j+ai i*ai j)≤A i*B j+B i*A j := localGram _ _ _ _
  have sums (i:V m):2*(ar i*total m ar+ai i*total m ai)≤A i*total m B+B i*total m A := by
    have e:=total_mono m _ _ (localBound i)
    simpa only [total_mul,total_add] using e
  have double:=total_mono m _ _ sums
  simp only [total_mul,total_add,total_right] at double
  have ⟨r,i⟩:=total_coord C m (fun p=>f p*g p)
  simp only [C.mr,C.mi] at r i
  change (C.coord (pair m f g)).re=total m ar at r
  change (C.coord (pair m f g)).im=total m ai at i
  change (C.coord (pair m f g)).re^2+(C.coord (pair m f g)).im^2≤total m A*total m B
  rw [r,i];grind
#print axioms sq_mul
#print axioms cs
end LQG.Canonical.ConePencil
