import LQG.Phenomenology.ShellJunction
import Mathlib.Analysis.Calculus.MeanValue

/-! # Vacuum-like shell: an orientation lost on squaring
For Eq. (34) of Belo et al. (arXiv:2611.14001v1), the outward
positive-root condition (63)–(64) fails at every open radius x>x₀.
The full w=−1 continuity family is classified here: the value forced
at the bounce does not select its homogeneous mode. -/
namespace LQG.Phenomenology.ShellJunction
open Real Set Filter
open scoped Topology
noncomputable section

def vacuum (K y:ℝ):ℝ:=-1-y^2+K*y

theorem vacuum_solves (K y:ℝ) (hy:0<y) (h1:y<1):
    HasDerivAt (vacuum K) (eqY (-1) y (vacuum K y)) y:=by
  have h:HasDerivAt (vacuum K) (-2*y+K) y:=by
    unfold vacuum
    convert (((hasDerivAt_id y).fun_pow 2).const_sub (-1) |>.add ((hasDerivAt_id y).const_mul K)) using 1 <;> first | rfl | (dsimp;ring)
  convert h using 1;unfold eqY vacuum;field_simp;ring

theorem vacuum_complete (s:ℝ→ℝ) (hs:∀y∈Ioo 0 1,HasDerivAt s (eqY (-1) y (s y)) y):
    ∃K:ℝ,∀y∈Ioo 0 1,s y=vacuum K y:=by
  let C:ℝ→ℝ:=fun y=>(s y+1+y^2)/y
  have hC (y:ℝ)(hy:y∈Ioo 0 1):HasDerivAt C 0 y:=by
    have h:=(((hs y hy).add_const 1).add ((hasDerivAt_id y).fun_pow 2)).div (hasDerivAt_id y) hy.1.ne'
    convert h using 1 <;> try rfl
    dsimp only [id,Pi.add_apply];unfold eqY;field_simp [hy.1.ne'];ring
  obtain ⟨K,hK⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun y hy=>(hC y hy).differentiableAt.differentiableWithinAt) (fun y hy=>(hC y hy).deriv)
  refine ⟨K,?_⟩;intro y hy;have h:=hK y hy
  apply (div_eq_iff hy.1.ne').mp at h;unfold vacuum;linarith

theorem vacuum_bounce_condition (K:ℝ):vacuum K 0= -1:=by simp [vacuum]

theorem vacuum_root (K y:ℝ) (hy:0<y) (h1:y<1):
    alpha y (vacuum K y)=y*(K-2*y)/(1-y^2):=by
  have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+y by linarith)]
  unfold alpha vacuum;field_simp;ring

theorem printed_vacuum_incompatible (M R x u:ℝ) (hR:0<R) (hx:R<x):
    ¬positiveRoot M R x u (-(2-R/x)/(4*π*R)):=by
  intro h
  have hsign:=((oriented_friedmann_iff ..).mp h).1
  have hx0:=hR.trans hx
  have hab:shellAlpha x (-(2-R/x)/(4*π*R))=2*(1-x/R):=by
    unfold shellAlpha;field_simp [Real.pi_ne_zero,hx0.ne',hR.ne'];ring
  rw [hab] at hsign;have hh:= (one_lt_div hR).mpr hx;linarith

theorem vacuum_outward_iff (K:ℝ):
    (∀y∈Ioo 0 1,0 ≤ alpha y (vacuum K y)) ↔ 2≤K:=by
  have hs (y:ℝ)(hy:y∈Ioo 0 1):0≤alpha y (vacuum K y) ↔ 2*y≤K:=by
    rw [vacuum_root K y hy.1 hy.2]
    have hd:0<1-y^2:=by nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0<1+y by linarith [hy.1])]
    rw [le_div_iff₀ hd,zero_mul,mul_nonneg_iff_of_pos_left hy.1];exact sub_nonneg
  constructor
  · intro h;by_contra! hK
    let y:=max (1/2:ℝ) ((2+K)/4)
    have hy:y∈Ioo 0 1:=⟨lt_of_lt_of_le (by norm_num) (le_max_left ..),max_lt (by norm_num) (by linarith)⟩
    have hmax:(2+K)/4≤y:=le_max_right ..
    have h':=(hs y hy).mp (h y hy);linarith
  · intro h y hy;apply (hs y hy).mpr;linarith [hy.2]

end
end LQG.Phenomenology.ShellJunction
#print axioms LQG.Phenomenology.ShellJunction.printed_vacuum_incompatible
#print axioms LQG.Phenomenology.ShellJunction.vacuum_complete
