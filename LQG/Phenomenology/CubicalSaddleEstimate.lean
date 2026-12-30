import LQG.Phenomenology.CubicalOrthogonalFrames

/-! # Uniform error estimate for the three-axis Gauss Haar integrand
The cubic return factor is compared to the square of the scalar radial
coordinate r=a². Their first variations at either central SU₂ element
coincide; the quadratic error can be integrated exactly. -/
namespace LQG.Phenomenology.CubicalReduction
open LQG.Kinematics.Graph
open Real Finset
noncomputable section

theorem unit_pattern_bounds (r x y z:ℝ) (hr:0≤r) (hx:0≤x) (hy:0≤y) (hz:0≤z)
    (h:r+x+y+z=1):
    let p:=(r+x)*(r+y)*(r+z)
    0≤p ∧ r≤1 ∧ |p-r^2|≤(1-r)^2 ∧ (1/2≤r→p≤r) ∧ (r≤1/2→p≤2/3):=by
  let a:=1-(r+x);let b:=1-(r+y);let c:=1-(r+z)
  have ha:0≤a:=by dsimp [a];linarith
  have hb:0≤b:=by dsimp [b];linarith
  have hc:0≤c:=by dsimp [c];linarith
  have a1:0≤1-a:=by dsimp [a];linarith
  have b1:0≤1-b:=by dsimp [b];linarith
  have c1:0≤1-c:=by dsimp [c];linarith
  have hs:r=1-(a+b+c)/2:=by dsimp [a,b,c];linarith
  let p:=(1-a)*(1-b)*(1-c)
  have hp:p=(r+x)*(r+y)*(r+z):=by dsimp [p,a,b,c];ring
  change 0≤_ ∧ _;rw [←hp]
  have plo:p≥1-(a+b+c):=by
    dsimp [p];nlinarith [mul_nonneg (mul_nonneg ha hb) c1,mul_nonneg ha hc,mul_nonneg hb hc]
  have phi:p≤1-(a+b+c)+(a+b+c)^2/2:=by
    dsimp [p];nlinarith [mul_nonneg (mul_nonneg ha hb) hc,sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have per{u v w:ℝ}(hu:0≤1-u)(hv:0≤1-v)(hw:0≤1-w)(v0:0≤v)(w0:0≤w):
      (1-u)*(1-v)*(1-w)≤1-u:=
    (mul_le_of_le_one_right (mul_nonneg hu hv) (by linarith)).trans
      (mul_le_of_le_one_right hu (by linarith))
  have perA:p≤1-a:=per a1 b1 c1 hb hc
  have perB:p≤1-b:=by dsimp [p];convert per b1 a1 c1 ha hc using 1 <;> ring
  have perC:p≤1-c:=by dsimp [p];convert per c1 b1 a1 hb ha using 1 <;> ring
  have hdiff:|p-r^2|≤(1-r)^2:=by rw [hs];exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨mul_nonneg (mul_nonneg a1 b1) c1,by linarith,hdiff,?_,?_⟩
  · intro hmain;have := (abs_le.mp hdiff).2
    nlinarith [mul_nonneg (show 0≤1-r by linarith) (show 0≤2*r-1 by linarith)]
  · intro hsmall;linarith

theorem frame_pattern_bounds (g:SU2):
    0≤pattern g ∧ radial g≤1 ∧ |pattern g-radial g^2|≤(1-radial g)^2 ∧
    (1/2≤radial g→pattern g≤radial g)∧(radial g≤1/2→pattern g≤2/3):=by
  have hu:=sphere_identity g
  simp only [Fin.sum_univ_three] at hu
  simpa only [pattern,Fin.prod_univ_three] using unit_pattern_bounds (radial g)
    (axisSquare g 0) (axisSquare g 1) (axisSquare g 2)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by linarith)

theorem saddle_error (g:SU2) (n:ℕ):
    |pattern g^(n+1)-(radial g^2)^(n+1)| ≤ (2/3:ℝ)^(n+1)+
      ((n:ℝ)+1)*(1-radial g)^2*radial g^n:=by
  obtain ⟨hp,hr,hD,hlarge,hsmall⟩:=frame_pattern_bounds g
  have hr0:0≤radial g:=sq_nonneg _
  have hb:0≤radial g^2:=sq_nonneg _
  by_cases h:1/2≤radial g
  · have hm:max |pattern g| |radial g^2|≤radial g:=by
      rw [abs_of_nonneg hp,abs_of_nonneg hb];exact max_le (hlarge h) (by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)])
    have hh:=abs_pow_sub_pow_le (pattern g) (radial g^2) (n+1)
    rw [Nat.add_sub_cancel,Nat.cast_succ] at hh
    have hbnd:|pattern g-radial g^2| *((n:ℝ)+1)*max |pattern g| |radial g^2|^n≤
        ((n:ℝ)+1)*(1-radial g)^2*radial g^n:=by
      rw [mul_comm ((n:ℝ)+1)];gcongr
    exact (hh.trans hbnd).trans (le_add_of_nonneg_left (by positivity))
  · have h2:=hsmall (le_of_not_ge h)
    have h3:radial g^2≤2/3:=by nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)]
    have hsmall':|pattern g^(n+1)-(radial g^2)^(n+1)|≤(2/3:ℝ)^(n+1):=by
      apply abs_le.mpr;constructor
      · linarith [pow_le_pow_left₀ hb h3 (n+1),pow_nonneg hp (n+1)]
      · linarith [pow_le_pow_left₀ hp h2 (n+1),pow_nonneg hb (n+1)]
    exact hsmall'.trans (le_add_of_nonneg_right (by positivity))

end
end LQG.Phenomenology.CubicalReduction
#print axioms LQG.Phenomenology.CubicalReduction.saddle_error
