import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
/-! Actual interior angles of a timelike Regge hinge: its orthogonal 2-plane
is Euclidean. Vary the squared length s of the retained interior segment,
keeping all boundary lengths fixed. No rank-one Hessian formula in this leaf. -/
noncomputable section
namespace LQG.Continuum.Pachner42
open Real
def angle (P Z:ℝ→ℝ)(s:ℝ):ℝ:=arccos (Z s / sqrt (P s))
/-- P is the product of two projected edge norm-squares, Z is their inner
product. The derivative below is the oriented interior arccos, not its square. -/
theorem angle_deriv {P Z:ℝ→ℝ}{dP dZ s:ℝ}(p:HasDerivAt P dP s)(z:HasDerivAt Z dZ s)
    (K:Z s^2<P s):
    HasDerivAt (angle P Z) ((Z s*dP/(2*P s)-dZ)/sqrt (P s-Z s^2)) s:=by
  have H:0<P s:=by nlinarith [sq_nonneg (Z s)]
  have N:=Real.sqrt_pos.mpr H
  have Q:0<P s-Z s^2:=by linarith
  have E:1-(Z s/sqrt (P s))^2=(P s-Z s^2)/P s:=by
    rw [div_pow,Real.sq_sqrt H.le];field_simp
  have J:0<1-(Z s/sqrt (P s))^2:=E.symm ▸ (div_pos Q H)
  have h1:Z s/sqrt (P s)≠-1:=by intro h;rw [h] at J;norm_num at J
  have h2:Z s/sqrt (P s)≠1:=by intro h;rw [h] at J;norm_num at J
  have F:=(Real.hasDerivAt_arccos h1 h2).comp s (z.div (p.sqrt H.ne') N.ne')
  apply F.congr_deriv
  rw [E,Real.sqrt_div Q.le]
  field_simp [(Real.sqrt_pos.mpr Q).ne',N.ne',H.ne']
  nlinarith [Real.sq_sqrt H.le,show Z s*dP*(sqrt (P s))^2=Z s*dP*P s by rw [Real.sq_sqrt H.le]]
/-- w_k is the vector from the edge midpoint to vertex k, orthogonal to (01),
with norm² h=c-s/4 when s_0k=s_1k=c. Off-diagonals use the actual boundary
lengths d (partner) and e (crossed). Subtracting the w_k projection produces
the true normal-plane Gram matrix, without differentiating simplex volumes. -/
def midpointNorm (c s:ℝ):ℝ:=c-s/4
def pairProj (c d₁ d₂ d₃ s:ℝ):ℝ:=
 let h:=midpointNorm c s
 (h-d₃/2)-(h-d₁/2)*(h-d₂/2)/h
def pairVal (h d₁ d₂ d₃:ℝ):ℝ:=(h-d₃/2)-(h-d₁/2)*(h-d₂/2)/h
def pairSlope (h d₁ d₂:ℝ):ℝ:= -(d₁*d₂)/(16*h^2)
theorem pair_value (c d₁ d₂ d₃ s:ℝ):pairProj c d₁ d₂ d₃ s=pairVal (midpointNorm c s) d₁ d₂ d₃:=rfl
theorem proj_deriv (c d₁ d₂ d₃ s:ℝ)(H:midpointNorm c s≠0):
 HasDerivAt (pairProj c d₁ d₂ d₃) (pairSlope (midpointNorm c s) d₁ d₂) s:=by
  have h:HasDerivAt (midpointNorm c) (-(1/4)) s:=by
    convert ((hasDerivAt_id s).div_const 4).const_sub c using 1 <;>first | rfl | ring
  have a:=h.sub_const (d₁/2);have b:=h.sub_const (d₂/2)
  have f:=(h.sub_const (d₃/2)).sub ((a.mul b).div h H)
  apply f.congr_deriv
  dsimp;unfold pairSlope;field_simp;ring
def hingeArea (c s:ℝ):ℝ:=sqrt (-s*midpointNorm c s)/2
theorem area_deriv (c s:ℝ)(K:0< -s*midpointNorm c s):
    HasDerivAt (hingeArea c) ((s/2-c)/(4*sqrt (-s*midpointNorm c s))) s:=by
  have h:HasDerivAt (midpointNorm c) (-(1/4)) s:=by
    convert ((hasDerivAt_id s).div_const 4).const_sub c using 1 <;>first | rfl | ring
  apply (((((hasDerivAt_id s).neg).mul h).sqrt K.ne').div_const 2).congr_deriv
  dsimp;field_simp [(Real.sqrt_pos.mpr K).ne'];unfold midpointNorm;ring
#print axioms angle_deriv
#print axioms proj_deriv
end LQG.Continuum.Pachner42
