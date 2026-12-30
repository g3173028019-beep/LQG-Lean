import LQG.Canonical.ChangingSpinNestedResidual
/-! A posteriori error bar at non-real frequency for the physical
word-tree Green probe. Solve one finite ball and compute one shell
recursion. It bounds the discrepancy to EVERY larger Dirichlet ball,
irrespective of the number of unseen layers. Unlike moment matching
this is a spectral-response certificate at a specified frequency. -/
namespace LQG.Canonical.ConeHP
open Lean.Grind Std
open ConePencil
variable {R K S:Type} [Field R] [CommRing K] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem damped_loss (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R)
    (hr:0<r) (hw:∀s b,0≤w s b) (m:Nat) (s:S):
    r*(green next shift w r m s).loss≤1 := by
  let p:=green next shift w r m s
  have e:=uniform_disk next shift w r hr hw m s
  change r^2*(p.re^2+p.loss^2)≤1 at e
  have non:=OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=r)) (OrderedRing.sq_nonneg (a:=p.re))
  have sq:(r*p.loss)^2≤1:=by grind
  change r*p.loss≤1
  by_cases h:r*p.loss≤1
  · exact h
  · have lt:1<r*p.loss:=by grind
    have pos:0<r*p.loss:=by grind
    have k:=OrderedRing.mul_lt_mul_of_pos_right lt pos
    grind

theorem estimate (L:Lift R K) (C:Chart K R)
    (next:S→Bool→S) (shift:S→R) (w:S→Bool→R) (r:R) (hr:0<r) (hw:∀s b,0≤w s b)
    (a:S→Bool→K) (squared:∀s b,a s b*a s b=L.f (w s b))
    (rates:∀s b,absSq C (a s b)=w s b) (coordinates:∀p,absSq C (value L p)=size p)
    (m extra:Nat) (s:S) :
    r^2*absSq C (value L (green next shift w r m s)-
      value L (green next shift w r ((m+1)+extra) s))≤flux next w (green next shift w r) m s := by
  let G:=green next shift w r
  let F:=fun k=>fieldColumn next a (fun j t=>value L (G j t)) k
  let n:=(m+1)+extra
  let big:=F n s
  let small:=F m s
  let res:=pad (m+1) (defect next a m s small) extra
  let trial:=pad (m+1) (extend m small) extra
  have hu(k:Nat)(t:S)(p:V k):pencil next (diagonal L shift r) a k t (F k t) p=spike 1 p:=
    homogeneous L next shift w r hr hw a squared k t p
  have eq:=bare_error next (diagonal L shift r) a n s big trial res (hu n s)
    (padded_source next (diagonal L shift r) a m extra s small (hu m s))
  have ev:trial .root=value L (G m s):=by
    dsimp only [trial];rw [pad_root,ext_root];rfl
  change trial .root-value L (G n s)=pair n big res at eq
  rw [ev] at eq
  have coeff(k:Nat)(t:S)(q:V k):absSq C (F k t q)=weight next w G k t q:=
    weight_column L next w G a (absSq C) (sq_mul C) coordinates rates k t q
  have energy:r*total n (fun p=>absSq C (big p))=(G n s).loss := by
    change r*total n (fun p=>absSq C (F n s p))=_
    simp only [coeff];exact ward next shift w r hr hw n s
  have norm:r^2*total n (fun p=>absSq C (big p))≤1 := by
    calc
      _ = r*(r*total n (fun p=>absSq C (big p))) := by grind
      _ = r*(G n s).loss := by rw [energy]
      _ ≤ 1 := damped_loss next shift w r hr hw n s
  have rimEq:total n (fun p=>absSq C (res p))=flux next w G m s := by
    unfold n res
    rw [norm_pad (absSq C) (sq_zero C),
      residual_norm next w a (absSq C) (sq_zero C) (sq_neg C) (sq_mul C) rates]
    exact computable_load L next w G a (absSq C) (sq_mul C) coordinates rates m s
  have pos:0≤total n (fun p=>absSq C (res p)):=by
    rw [←ConePencil.total_zero (F:=R) n]
    apply total_mono;intro q
    unfold absSq mag
    have u:=OrderedRing.sq_nonneg (a:=(C.coord (res q)).re)
    have v:=OrderedRing.sq_nonneg (a:=(C.coord (res q)).im)
    grind
  change r^2*absSq C (value L (G m s)-value L (G n s))≤flux next w G m s
  rw [eq,←rimEq]
  have c:=OrderedRing.mul_le_mul_of_nonneg_left (ConePencil.cs C n big res) (OrderedRing.sq_nonneg (a:=r))
  have f:=OrderedRing.mul_le_mul_of_nonneg_right norm pos
  grind
#print axioms damped_loss
#print axioms estimate
end LQG.Canonical.ConeHP
