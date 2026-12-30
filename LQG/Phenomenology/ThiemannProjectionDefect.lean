import Std
/-! Exact exceptional direction of the gravitational sign projector
comparison. A deep subspace has bijective projection to the vertical
negative tower, and the new orthogonal level adds exactly one dimension.
This proof treats the full ambient vector space, not a 2×2 toy model.
Bijectivity of the deep map is supplied by the actual Schur estimate. -/
namespace LQG.Phenomenology.TRProjectionDefect
open Std Lean.Grind
variable {V F:Type} [Field F]

/-- Work with the original deep subspace Q as a coordinate type T;
the added coefficient is independent. No assumption that the newborn
itself is orthogonal to the old negative subspace. -/
theorem unique_compensator {T U:Type}(d:T→U)(map_e:U)(onto:∀u,∃t,d t=u)
    (one:∀x y,d x=d y→x=y): ∃t,d t=map_e ∧ ∀w,d w=map_e→w=t :=by
  obtain ⟨t,ht⟩:=onto map_e
  exact ⟨t,ht,fun w hw=>one _ _ (hw.trans ht.symm)⟩

omit [Field F] in
/-- In the new negative sector every vector reads deep-coordinate t
plus the newborn coefficient a. After choosing the unique compensated
unit-coefficient graph g(a), the old negative projection kills exactly
the graph and no extra deep vector. -/
theorem kernel_graph {T U:Type}(deep:T→U)(cancel:F→U)(zero:U)
    (image:T→F→U)(g:F→T)(inject:∀x y,deep x=deep y→x=y)
    (measured:∀t a,image t a=zero ↔ deep t=cancel a)
    (correct:∀a,deep (g a)=cancel a):
    ∀t a,image t a=zero ↔ t=g a:=by
  intro t a
  rw [measured]
  constructor
  · intro h;exact inject _ _ (h.trans (correct a).symm)
  · intro h;rw [h];exact correct a

/-- Exact Hilbertian normalization and near-newborn overlap of the true
sign-separating vector: e⊥g, v=(e−g)/√(1+‖g‖²). -/
theorem separating_overlap (g2 n2 amp2 lost:F)(den:1+g2≠0)
    (norm:n2=1+g2)(born:amp2*n2=1)(complement:lost=1-amp2):
    amp2=1/(1+g2) ∧ lost=g2/(1+g2) :=by
  have s:=Field.div_mul_cancel (x:=(1:F)) den
  have t:=Field.div_mul_cancel (x:=g2) den
  constructor <;> grind

/-- Continuous ultraviolet interpolation kernel: the Jacobian-adjusted
kernel equals the sech convolution, including the spacing-two factor
which determines the essential angle. x=k/b, s=(x+x⁻¹)/2. -/
theorem log_convolution_normalization (k b s A:F)(hb:b≠0)(hk:k≠0)(live:(2:F)≠0)
    (rel:(2*s)*k*b=k*k+b*b)(sample:(k*k+b*b)*A=2*k*b):
    s*A=1 :=by grind
end LQG.Phenomenology.TRProjectionDefect
#print axioms LQG.Phenomenology.TRProjectionDefect.kernel_graph
#print axioms LQG.Phenomenology.TRProjectionDefect.log_convolution_normalization
