import LQG.Continuum.TwistedLaplacian
/-! Sharp lowest energy in each of the three twisted color Fourier families
in one fundamental Brillouin zone. If h directions are antiperiodic the
minimum is 4h sin²(π/(2s)); in a nonzero orthogonal twist h≥1 for every
adjoint color. This finite-box kinematic gap closes as s→∞. -/
noncomputable section
open Real
open scoped BigOperators
namespace LQG.Continuum.Sheet.Twist
open LQG.Continuum.Cube
def baseAngle (s:ℕ):ℝ:=Real.pi/(2*(s:ℝ))
def edgeFloor (s:ℕ) (b:F):ℝ:=if b=0 then 0 else 4*Real.sin (baseAngle s)^2
def colourFloor (s:ℕ) (v:Dir→Plane) (c:Fin 3):ℝ:=∑i:Dir,edgeFloor s (shift v c i)
theorem floor_edge {s:ℕ} (hs:0<s) (n:Fin s) (b:F):
    edgeFloor s b ≤ 4*Real.sin (freq s (n:ℤ) b/2)^2:=by
  rcases binary b with rfl|rfl
  · simp [edgeFloor];positivity
  · let δ:=baseAngle s
    have hs0:0<(s:ℝ):=by exact_mod_cast hs
    have hs1:1≤(s:ℝ):=by exact_mod_cast hs
    have hδ:0<δ:=by unfold δ baseAngle;positivity
    have wid:2*(s:ℝ)*δ=Real.pi:=by unfold δ baseAngle;field_simp
    have hn0:0≤(n:ℝ):=by positivity
    have hn1:(n:ℝ)+1≤(s:ℝ):=by exact_mod_cast n.isLt
    let u:=(2*(n:ℝ)+1)*δ
    have hu:freq s (n:ℤ) 1/2=u:=by unfold u δ baseAngle freq;rw [show (1:F).val=1 from rfl];push_cast;ring
    have lo:δ≤u:=by unfold u;nlinarith [mul_nonneg hn0 hδ.le]
    have hi:u≤Real.pi-δ:=by unfold u;nlinarith [mul_nonneg (sub_nonneg.mpr hn1) hδ.le]
    have hπ:δ≤Real.pi/2:=by linarith only [lo,hi]
    have hsin:Real.sin δ ≤ Real.sin u:=by
      rcases le_total u (Real.pi/2) with hl|hr
      · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hl lo
      · rw [←Real.sin_pi_sub u]
        apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]
    have vpos:0≤Real.sin δ:=Real.sin_nonneg_of_nonneg_of_le_pi hδ.le (by linarith [Real.pi_pos])
    rw [hu];simp only [edgeFloor,one_ne_zero,ite_false]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ vpos hsin 2) (by norm_num)
theorem floor_all {s:ℕ} (hs:0<s) (n:Dir→Fin s) (v:Dir→Plane) (c:Fin 3):
    colourFloor s v c ≤ energy (momentum s (fun i=>(n i:ℤ)) v c):=
  Finset.sum_le_sum fun i _=>floor_edge hs (n i) (shift v c i)
theorem floor_attained (s:ℕ) (v:Dir→Plane) (c:Fin 3):
    energy (momentum s (fun _=>0) v c)=colourFloor s v c:=by
  apply Finset.sum_congr rfl;intro i _
  rcases binary (shift v c i) with h|h <;> simp [momentum,h,freq,show (1:F).val=1 from rfl,show (0:F).val=0 from rfl,edgeFloor,baseAngle] <;> ring_nf
theorem nontrivial_gap {s:ℕ} (hs:0<s) {v:Dir→Plane} {i j:Dir} (h:omega (v i) (v j)=1) (c:Fin 3):
    0<colourFloor s v c:=by
  obtain ⟨k,hk⟩:=no_neutral_colour h c
  have hk':shift v c k=1:=hk
  apply Finset.sum_pos' (fun i _=>by rcases binary (shift v c i) with hi|hi <;> simp [edgeFloor,hi] <;> positivity)
  refine ⟨k,Finset.mem_univ _,?_⟩
  rw [hk'];simp only [edgeFloor,one_ne_zero,ite_false]
  have hs':(1:ℝ) ≤ s:=by exact_mod_cast hs
  have hd0:0<baseAngle s:=by unfold baseAngle;positivity
  have hd1:baseAngle s<Real.pi:=by unfold baseAngle;apply (div_lt_iff₀ (by positivity)).2;nlinarith [mul_le_mul_of_nonneg_left hs' Real.pi_pos.le,Real.pi_pos]
  have hp:=Real.sin_pos_of_pos_of_lt_pi hd0 hd1
  positivity
#print axioms floor_all
#print axioms floor_attained
#print axioms nontrivial_gap
end LQG.Continuum.Sheet.Twist
