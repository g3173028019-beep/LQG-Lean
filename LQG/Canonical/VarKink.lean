import LQG.Canonical.VarTetra

/-! A concrete ordered three-kink decoration of each displaced
regular tetrahedral vertex in a Euclidean normal chart. Two kinks
are O(ε²) away, the innermost O(ε⁸); all three inter-kink distances
are distinct, and their *squared* minimum/maximum ratio has its
prescribed quarter limit. This is the actual metric factor of
2205.10779v2 (2.22), (3.8) for an isolated triple of kinks. -/
namespace LQG.Canonical.VarTetra
noncomputable section
open Matrix Finset LQG.Geometry.FluxTetrahedron
def sqD (p q:V):ℝ :=(p-q) ⬝ᵥ (p-q)
def radius:ℝ:=(Real.sqrt 28-1)/3
theorem radius_bounds:1<radius ∧ radius<3/2:=by
  have h:=Real.sq_sqrt (by norm_num : (0:ℝ)≤28)
  have hn:=Real.sqrt_nonneg 28
  unfold radius;constructor <;> nlinarith
theorem radius_eq:radius^2+2*radius/3+1=4:=by
  unfold radius;linear_combination (1/9:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ)≤28)

theorem ray_dist {i j:E} (h:i≠j) (r s:ℝ):sqD (r • edge i) (s • edge j)=r^2+s^2+2*r*s/3:=by
  simp [sqD,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,inner,h,Ne.symm h];ring

def dFar (ε:ℝ) (a b:E):=sqD ((radius*ε^2) •edge a) (ε^2 •edge b)
def dMid (ε:ℝ) (a c:E):=sqD ((radius*ε^2) •edge a) (ε^8 •edge c)
def dNear (ε:ℝ) (b c:E):=sqD (ε^2 •edge b) (ε^8 •edge c)
def weight (ε:ℝ):ℝ:=(1+2*ε^6/3+ε^12)/4

theorem far {a b:E} (h:a≠b) (ε:ℝ):dFar ε a b=4*ε^4:=by
  unfold dFar;rw [ray_dist h];linear_combination ε^4*radius_eq
theorem mid {a c:E} (h:a≠c) (ε:ℝ):dMid ε a c=ε^4*(radius^2+2*radius*ε^6/3+ε^12):=by
  unfold dMid;rw [ray_dist h];ring
theorem near {b c:E} (h:b≠c) (ε:ℝ):dNear ε b c=ε^4*(1+2*ε^6/3+ε^12):=by
  unfold dNear;rw [ray_dist h];ring

theorem inequalities {a b c:E} (hab:a≠b) (hac:a≠c) (hbc:b≠c) {ε:ℝ} (hp:0<ε) (hu:ε<1/2):
    0<dNear ε b c ∧ dNear ε b c<dMid ε a c ∧ dMid ε a c<dFar ε a b:=by
  rw [near hbc,mid hac,far hab]
  have ep:0<ε^4:=by positivity
  have ez:0<ε^6:=by positivity
  have eu:ε^6<1/4:=lt_trans (pow_lt_pow_left₀ hu hp.le (by decide:6≠0)) (by norm_num)
  have s:ε^12=(ε^6)^2:=by ring
  obtain ⟨r1,r2⟩:=radius_bounds
  refine ⟨by positivity,mul_lt_mul_of_pos_left ?_ ep,?_⟩
  · nlinarith [mul_pos (sub_pos.mpr r1) (show 0<radius+1 by linarith),mul_pos (sub_pos.mpr r1) ez]
  · rw [mul_comm 4, s];apply mul_lt_mul_of_pos_left _ ep
    nlinarith [mul_pos (sub_pos.mpr r2) (show 0<3/2+radius by linarith),mul_nonneg (sub_nonneg.mpr r2.le) ez.le,
      mul_pos (sub_pos.mpr eu) (show 0<1/4+ε^6 by linarith)]

def measuredWeight (ε:ℝ) (a b c:E):ℝ:=
  (Real.sqrt (min (dNear ε b c) (min (dMid ε a c) (dFar ε a b)))/
   Real.sqrt (max (dNear ε b c) (max (dMid ε a c) (dFar ε a b))))^2

theorem measured (a b c:E) (hab:a≠b) (hac:a≠c) (hbc:b≠c) {ε:ℝ} (hp:0<ε) (hu:ε<1/2):
   measuredWeight ε a b c=weight ε :=by
  obtain ⟨p,q,r⟩:=inequalities hab hac hbc hp hu
  rw [measuredWeight,min_eq_left r.le,min_eq_left q.le,max_eq_right r.le,max_eq_right (q.trans r).le,
    div_pow,Real.sq_sqrt p.le,Real.sq_sqrt ((p.trans q).trans r).le,near hbc,far hab]
  unfold weight;field_simp [hp.ne']

#print axioms measured
end
end LQG.Canonical.VarTetra
