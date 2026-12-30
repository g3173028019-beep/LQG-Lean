import LQG.Phenomenology.HorizonMicrocanonicalBounds

/-! # The exact least area for any marked rotating sector
At fixed real area unit u and external colour c=2J the least allowable
puncture area is f(c)=u√[c(c+2)]. This is a triangle inequality for the
*actual* area spectrum and each real fusion output, not a linearized Kerr
bound. Adding a second nontrivial spin makes the triangle strict. -/
namespace LQG.Phenomenology.Horizon.AllSpin
open Real Finset
noncomputable section

private def lengthOf(a:ℕ):ℝ:=sqrt ((a:ℝ)*(a+2))
private theorem lsq(a:ℕ):lengthOf a^2=(a:ℝ)*(a+2):=Real.sq_sqrt (by positivity)
private theorem length_ge(a:ℕ):(a:ℝ)≤lengthOf a:=by apply le_sqrt_of_sq_le;nlinarith [Nat.cast_nonneg (α:=ℝ) a]
private theorem length_gt {a:ℕ}(h:0<a):(a:ℝ)<lengthOf a:=by
  have ha:0<(a:ℝ):=by exact_mod_cast h
  have hs:=lsq a;have he:=length_ge a;by_contra! hc;rw [le_antisymm hc he] at hs;nlinarith only [hs,ha]

theorem area_mono {a b:ℕ}(h:a≤b){u:ℝ}(hu:0<u):colorArea u a≤colorArea u b:=by
  unfold colorArea;apply mul_le_mul_of_nonneg_left _ hu.le;apply sqrt_le_sqrt
  have H:(a:ℝ)≤b:=by exact_mod_cast h
  exact mul_le_mul H (by linarith only [H]) (by positivity) (by positivity)

private theorem length_sum_sq(a b:ℕ):lengthOf (a+b)^2=lengthOf a^2+lengthOf b^2+2*(a:ℝ)*b:=by rw [lsq,lsq,lsq];push_cast;ring

theorem area_subadd (a b:ℕ){u:ℝ}(hu:0<u):colorArea u (a+b)≤colorArea u a+colorArea u b:=by
  have h0(a:ℕ):0≤lengthOf a:=Real.sqrt_nonneg _
  have h1:=mul_le_mul (length_ge a) (length_ge b) (by positivity) (h0 a)
  change u*lengthOf (a+b)≤u*lengthOf a+u*lengthOf b;rw [←mul_add];apply mul_le_mul_of_nonneg_left _ hu.le
  nlinarith only [length_sum_sq a b,h0 (a+b),h0 a,h0 b,h1]

theorem area_strict_subadd {a b:ℕ}(ha:0<a)(hb:0<b){u:ℝ}(hu:0<u):colorArea u (a+b)<colorArea u a+colorArea u b:=by
  have ha':0<(a:ℝ):=by exact_mod_cast ha
  have hb':0<(b:ℝ):=by exact_mod_cast hb
  have p:=mul_lt_mul_of_pos_right (length_gt ha) hb'
  have q:=mul_le_mul_of_nonneg_left (length_ge b) (ha'.le.trans (length_ge a))
  change u*lengthOf (a+b)<u*lengthOf a+u*lengthOf b;rw [←mul_add];apply mul_lt_mul_of_pos_left _ hu
  have z:0≤lengthOf (a+b):=Real.sqrt_nonneg _
  have w:0≤lengthOf a+lengthOf b:=add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith only [p,q,length_sum_sq a b,z,w]

theorem edge_charge(a c j:ℕ):c≤a+output a c j:=by unfold output low;omega

theorem sector_empty_below {k c:ℕ}{u A:ℝ}(hu:0<u)(hA:0≤A)(hA':A<colorArea u c):micro k u hu A c=0:=by
  generalize hm:⌊A/u⌋₊=m
  induction m using Nat.strong_induction_on generalizing A c with
  | ind m ih=>
    have hc:c≠0:=by rintro rfl;simp [colorArea] at hA';linarith
    rw [micro,if_pos hA,if_neg hc,zero_add];apply sum_eq_zero;intro a ha;apply sum_eq_zero;intro j hj
    split_ifs with h
    · let d:=output (a+1) c j
      have H:colorArea u c≤colorArea u (a+1)+colorArea u d:=(area_mono (edge_charge (a+1) c j) hu).trans (area_subadd (a+1) d hu)
      exact ih _ ((budget_decreases hu h).trans_le hm.le) (sub_nonneg.mpr h) (show A-colorArea u (a+1)<colorArea u d by linarith) rfl
    · rfl

end
end LQG.Phenomenology.Horizon.AllSpin
#print axioms LQG.Phenomenology.Horizon.AllSpin.sector_empty_below
