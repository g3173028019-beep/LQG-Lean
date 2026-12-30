import Std
/-! Construct the compensated sign-separating tape by a convergent
iteration of the true old negative projection P and the retained deep
new negative projection Q. The residual identity and a priori
geometric bounds for every iterate are proved here; the original
continuum Schur estimate supplies the contraction constant. -/
namespace LQG.Phenomenology.TRThresholdPreparation
open Std Lean.Grind

def corrector {V:Type} (add:V→V→V)(sub:V→V→V)(P Q:V→V)(zero e:V):Nat→V×V
  | 0=>(zero,P e)
  | n+1=>let (g,r):=corrector add sub P Q zero e n
         (add g (Q r),sub r (P (Q r)))

/-- The reported residual is always exactly Pe−Pg_m; in particular the
computable corrected vector e−g_m has the stated old-subspace leakage. -/
theorem measured_residual {V:Type} (add sub:V→V→V)(P Q:V→V)(zero e:V)
    (z:sub (P e) (P zero)=P e)
    (lin:∀x y,P (add x y)=add (P x) (P y))
    (chain:∀u x y,sub u (add x y)=sub (sub u x) y)(m:Nat):
    (corrector add sub P Q zero e m).2=
    sub (P e) (P (corrector add sub P Q zero e m).1):=by
  induction m with
  | zero=>simp only [corrector];exact z.symm
  | succ n ih=>
    simp only [corrector,lin,chain]
    rw [←ih]

variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- If the true positive operator P(1−Q)P has norm at most δ², the
actual residual norms decrease at least geometrically, not merely
pointwise without a rate. -/
theorem residual_rate {V:Type}(add sub:V→V→V)(P Q:V→V)(zero e:V)
    (size:V→R)(inside:V→Prop)(start:inside (P e))
    (stable:∀r,inside r→inside (sub r (P (Q r))))
    (δ2:R)(nonneg:0≤δ2)(shrink:∀r,inside r→size (sub r (P (Q r)))≤δ2*size r)
    (m:Nat):
    inside (corrector add sub P Q zero e m).2 ∧
    size (corrector add sub P Q zero e m).2≤δ2^m*size (P e):=by
  induction m with
  | zero=>simp only [corrector,Semiring.pow_zero];exact ⟨start,by grind⟩
  | succ n ih=>
    simp only [corrector,Semiring.pow_succ]
    have h:=shrink _ ih.1
    have b:=OrderedRing.mul_le_mul_of_nonneg_left ih.2 nonneg
    exact ⟨stable _ ih.1,by grind⟩

/-- Fidelity between the exactly separating old-positive state and the
old-positive projection of the uncompensated newborn. This is not the
overlap with the unprojected source tape. -/
theorem projected_fidelity (p g norm2 fid:R)(z:(1-p)*(1+g)≠0)
    (den:norm2=(1-p)*(1+g))(measured:fid*norm2=1):
    1-fid=((1-p)*g-p)/((1-p)*(1+g)) :=by
  have d:=Field.div_mul_cancel (x:=(1-p)*g-p) z
  grind

end LQG.Phenomenology.TRThresholdPreparation
#print axioms LQG.Phenomenology.TRThresholdPreparation.measured_residual
#print axioms LQG.Phenomenology.TRThresholdPreparation.residual_rate
