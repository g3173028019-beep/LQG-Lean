import LQG.SpinFoam.NormalizedFaceDerivative

/-! Blow up degenerating transported spinors by recording their unit
directions and their *nonnegative* normalized lengths separately.
The cleared logarithmic derivative is a polynomial on these variables,
even when either length tends to zero. It detects the two-column incidence
on every real-saturated limiting face, including the exceptional divisor. -/
namespace LQG.SpinFoam.AngularTriangle.Projective
open Complex Matrix
open scoped ComplexConjugate
noncomputable section
def pull(M:Mat2)(w:Spinor):Spinor:=(conj (M 0 0)*w.1+conj (M 1 0)*w.2,conj (M 0 1)*w.1+conj (M 1 1)*w.2)
theorem adj(M:Mat2)(a w:Spinor):herm a (pull M w)=herm (act M a) w:=by simp [herm,pull,act];ring

def crossQ(a b ξ χ:Spinor):ℂ:=herm a ξ*herm χ b
def reduced(s t:ℝ)(v w:ℂ):ℂ:=(s:ℂ)*w-(t:ℂ)*v
def cleared(n:ℕ)(p s t:ℝ)(v w l r h k:ℂ):ℂ:=
  (n:ℂ)*((t:ℂ)*l*k+(s:ℂ)*h*r-h*k*((t:ℂ)*v.re+(s:ℂ)*w.re))+
    I*h*k*(2*(p:ℂ))*((s:ℂ)*w.re-(t:ℂ)*v.re)
def symbol(n:ℕ)(p s t:ℝ)(M N:Mat2)(a b ξ χ w:Spinor):ℂ:=
  cleared n p s t (herm a (pull M w)) (herm b (pull N w))
    (herm (pull M w) ξ) (herm χ (pull N w)) (herm a ξ) (herm χ b)
theorem at_peak(n:ℕ)(p s t:ℝ)(v w c d:ℂ):
    cleared n p s t v w (c*conj v) (conj d*w) c (conj d)=
      I*(c*conj d)*(spinPhaseSlope n p (reduced s t v w):ℝ):=by
  apply Complex.ext <;>simp [cleared,spinPhaseSlope,reduced,Complex.mul_re,Complex.mul_im] <;>ring
theorem symbol_peak(n:ℕ)(p s t:ℝ)(M N:Mat2)(a b w:Spinor)(ua:sizeSq a=1)(ub:sizeSq b=1)(c d:ℂ):
    symbol n p s t M N a b (scale c a) (scale d b) w=
      I*(c*conj d)*(spinPhaseSlope n p (reduced s t (herm a (pull M w)) (herm b (pull N w))):ℝ):=by
  unfold symbol;simp only [herm_scale_right,herm_scale_left,herm_self_size,ua,ub,ofReal_one,mul_one]
  rw [herm_swap (pull M w) a];exact at_peak .. 
theorem reduced_linear(s t:ℝ)(M N:Mat2)(a b w:Spinor)(c:ℂ):
    reduced s t (herm a (pull M (scale c w))) (herm b (pull N (scale c w)))=c*reduced s t (herm a (pull M w)) (herm b (pull N w)):=by
  rw [adj,adj,herm_scale_right,herm_scale_right,adj,adj];unfold reduced;ring
theorem weighted_double_columns {M N:Mat2}{z a b:Spinor}{s t:ℝ}(uz:sizeSq z=1)(ua:sizeSq a=1)(ub:sizeSq b=1)
    (ma:pull M z=scale s a)(nb:pull N z=scale t b):
    areaDet (act M a) (act N b)=conj (reduced s t (herm a (pull M (antipode z))) (herm b (pull N (antipode z)))) ∧
    areaDet (act M (antipode a)) (act N (antipode b))=0:=by
  have coord(G:Mat2)(w v:Spinor)(r:ℝ)(e:pull G z=scale r v):herm z (act G w)=(r:ℂ)*herm v w:=by
    rw [herm_swap z _,←adj,e,herm_scale_right,map_mul,conj_ofReal,←herm_swap]
  have pl(A B:Spinor):areaDet A B=herm z A*herm (antipode z) B-herm z B*herm (antipode z) A:=by
    have raw:herm z A*herm (antipode z) B-herm z B*herm (antipode z) A=(sizeSq z:ℂ)*areaDet A B:=by
      simp [herm,antipode,areaDet,sizeSq,normSq_eq_conj_mul_self];ring
    simpa [uz] using raw.symm
  constructor
  · rw [pl,coord _ _ _ _ ma,coord _ _ _ _ nb,herm_self_size,herm_self_size,ua,ub,ofReal_one,mul_one,mul_one,herm_swap (antipode z) _,herm_swap (antipode z) _,←adj,←adj]
    simp [reduced]
  · rw [pl,coord _ _ _ _ ma,coord _ _ _ _ nb]
    have ort(q:Spinor):herm q (antipode q)=0:=by simp [herm,antipode];ring
    rw [ort,ort];ring
theorem exceptional_match {M N:Mat2}{z a b ξ χ:Spinor}{s t p:ℝ}{n:ℕ}
    (uz:sizeSq z=1)(ua:sizeSq a=1)(ub:sizeSq b=1)
    (ma:pull M z=scale s a)(nb:pull N z=scale t b)
    (alignA:∃c:ℂ,c≠0 ∧ ξ=scale c a)(alignB:∃d:ℂ,d≠0 ∧ χ=scale d b)
    (realTest:symbol (n+1) p s t M N a b ξ χ (antipode z)=0)
    (imagTest:symbol (n+1) p s t M N a b ξ χ (scale I (antipode z))=0):
    areaDet (act M ξ) (act N χ)=0 ∧ areaDet (act M (antipode ξ)) (act N (antipode χ))=0:=by
  obtain ⟨c,cn,rfl⟩:=alignA;obtain ⟨d,dn,rfl⟩:=alignB
  have nor:=mul_ne_zero I_ne_zero (mul_ne_zero cn ((map_ne_zero (starRingEnd ℂ)).mpr dn))
  rw [symbol_peak _ _ _ _ _ _ _ _ _ ua ub c d] at realTest imagTest
  rw [reduced_linear] at imagTest
  have x:=phase_tests_separate n p _ (ofReal_eq_zero.mp ((mul_eq_zero.mp realTest).resolve_left nor)) (ofReal_eq_zero.mp ((mul_eq_zero.mp imagTest).resolve_left nor))
  obtain ⟨hh,zero⟩:=weighted_double_columns uz ua ub ma nb
  rw [x,map_zero] at hh
  simp only [Magnetic.antipode_scale_factor,act_scale,area_scale,hh,zero,mul_zero,and_self]
#print axioms symbol_peak
#print axioms exceptional_match
end
end LQG.SpinFoam.AngularTriangle.Projective
