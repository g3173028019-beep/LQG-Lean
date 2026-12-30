import LQG.Canonical.SamuelEmbedding

/-! Radius/curvature aliases in the SO(3) holonomy: at any fixed nonzero
loop radius and fixed real γ, arbitrarily large R/ℓ are invisible to the
entire group element, not just to a single trace coefficient. Compare
C. Charles & E. R. Livine, Phys.Rev.D 92 (2015), 124031. -/
namespace LQG.Canonical.Samuel
open LQG.Canonical.Cartan4 Matrix
noncomputable section

def aliasK (γ : ℝ) (n : ℕ) := Real.sqrt (((n:ℝ)^2-1)/(1+γ^2))

theorem alias_sq (γ : ℝ) (n : ℕ) (hn : 2≤n) :
    0<aliasK γ n ∧ (1+γ^2)*(aliasK γ n)^2=(n:ℝ)^2-1 := by
  have nn : (2:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ)^2-1 := by nlinarith
  have d : 0<1+γ^2 := by positivity
  have z := Real.sq_sqrt (div_pos hp d).le
  refine ⟨Real.sqrt_pos.mpr (div_pos hp d),?_⟩
  unfold aliasK; rw [z]; field_simp

theorem alias_speed (γ : ℝ) (n : ℕ) (hn : 2≤n) :
    speed γ (aliasK γ n) (timeCoord (aliasK γ n))=n := by
  rw [hyperbolic_speed,(alias_sq γ n hn).2]
  rw [show (1:ℝ)+((n:ℝ)^2-1)=(n:ℝ)^2 by ring,Real.sqrt_sq]; positivity

theorem periodic_identity (γ k c : ℝ) (hc : c^2-k^2=1) (n : ℕ) (hs : speed γ k c=n) :
    transporter γ k c (2*Real.pi)=1 := by
  have si : Real.sin ((n:ℝ)*(2*Real.pi))=0 := by
    simpa using Real.sin_nat_mul_two_pi_sub 0 n
  have rzI : rz (-(n:ℝ)*(2*Real.pi))=1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rz,neg_mul,si,Real.cos_nat_mul_two_pi,Matrix.one_apply]
  unfold transporter rot
  rw [hs,rzI,Matrix.mul_one]
  apply (axes_ortho _ _ _).2.1
  simpa only [hs] using (boost_norm γ k c hc).2.2

theorem alias_unbounded (γ B : ℝ) (hB : 0≤B) :
    ∃ n : ℕ,2≤n ∧ B<aliasK γ n := by
  let d:=1+γ^2
  have hd : 0<d:=by dsimp [d]; positivity
  have hnpos : 0≤1+d*B^2 := by positivity
  let a:=Real.sqrt (1+d*B^2)
  have haz : a^2=1+d*B^2:= Real.sq_sqrt hnpos
  have hap : 0≤a:=Real.sqrt_nonneg _
  obtain ⟨n,hn⟩:=exists_nat_gt (a+2)
  have h2r : (2:ℝ)≤n := by linarith
  have h2 : 2≤n := by exact_mod_cast h2r
  have ns : a^2<(n:ℝ)^2 := by nlinarith [mul_pos (show 0<(n:ℝ)-a by linarith) (show 0<(n:ℝ)+a by linarith)]
  obtain ⟨kp,ks⟩:=alias_sq γ n h2
  refine ⟨n,h2,?_⟩
  by_contra! h
  have hpow : (aliasK γ n)^2≤B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hB kp.le)]
  have dle:=mul_le_mul_of_nonneg_left hpow hd.le
  change d*(aliasK γ n)^2=(n:ℝ)^2-1 at ks
  nlinarith

/-- A fixed spacetime circle passes through all these hypersurfaces. It is
not a comparison across differently sized loops. -/
theorem fixed_loop_invisible_curvature (γ R T B : ℝ) (hR : 0<R) (hB : 0≤B) :
    ∃ ℓ : ℝ,0<ℓ ∧ B<R/ℓ ∧
      (∀ t,hypLevel (centre T R ℓ) (profile T R t)= -ℓ^2) ∧
      transporter γ (R/ℓ) (timeCoord (R/ℓ)) (2*Real.pi)=1 := by
  obtain ⟨n,hn,big⟩:=alias_unbounded γ B hB
  let k:=aliasK γ n
  let ℓ:=R/k
  have kp : 0<k:=(alias_sq γ n hn).1
  have hp : 0<ℓ:=div_pos hR kp
  have eq : R/ℓ=k := by dsimp [ℓ]; field_simp
  refine ⟨ℓ,hp,by simpa only [eq] using big,fun t=>(shifted_hyperboloid T R ℓ t hp).1,?_⟩
  rw [eq]
  exact periodic_identity γ k _ (unit_boost k) n (alias_speed γ n hn)

#print axioms fixed_loop_invisible_curvature
end
end LQG.Canonical.Samuel
