import LQG.Geometry.FourDimensionalActualCurvature

/-! Actual Einstein residual and physical frame contraction on coordinate
metrics; the reference Einstein equation is a hypothesis on the independent
reference solution, not on the measured metric. The inverse-component
errors are derived using their actual inverse identity. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open Filter
open scoped Topology
noncomputable section

noncomputable def geometricWeyl (m mi : Point → Mat) (x : Point)
    (r s a b : I) : ℝ :=
  sumR (fun k => m x r k * curvatureField m mi x k s a b) -
    (1/2)*(m x r a*ricciField m mi x s b-m x r b*ricciField m mi x s a -
      m x s a*ricciField m mi x r b+m x s b*ricciField m mi x r a) +
    (1/6)*ricciScalarField m mi x*(m x r a*m x s b-m x r b*m x s a)

theorem geometric_weyl_eq (m mi : Point → Mat) (x : Point)
    (hi : inverseField m mi) (hr : FieldRegular m mi x) (r s a b : I) :
    geometricWeyl m mi x r s a b = weylField m mi x r s a b := by
  unfold geometricWeyl ricciScalarField ricciField
  simp_rw [curvature_field_eval m mi x hi hr]
  rfl

theorem geometric_weyl_stability (m mi n ni : Point → Mat) (x : Point)
    (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hm : inverseField m mi) (hn : inverseField n ni)
    (hmr : FieldRegular m mi x) (hnr : FieldRegular n ni x)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet n ni x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet n ni x) e) (r s a b : I) :
    |geometricWeyl m mi x r s a b-geometricWeyl n ni x r s a b| ≤
      lipschitz B (weyl r s a b)*max e (16*B*B*e) := by
  rw [geometric_weyl_eq m mi x hm hmr, geometric_weyl_eq n ni x hn hnr]
  exact weyl_stability B _ hB (he.trans (le_max_left _ _)) _ _ hx hy
    (completed_jet_error m mi n ni x B e hB he hm hn hx hy h) r s a b

/-- The actual four-dimensional matter residual, with independently
specified covariant stress tensor T. -/
noncomputable def einsteinResidual (m mi T : Point → Mat)
    (κ : ℝ) (x : Point) (i j : I) : ℝ :=
  geometricEinstein m mi x i j-κ*T x i j

theorem measured_residual_bound (m mi T q qi S : Point → Mat) (x : Point)
    (κ B e d : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hmr : FieldRegular m mi x) (hqr : FieldRegular q qi x)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet q qi x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet q qi x) e)
    (hS : ∀ i j, geometricEinstein q qi x i j=κ*S x i j)
    (hT : ∀ i j, |T x i j-S x i j| ≤ d) (i j : I) :
    |einsteinResidual m mi T κ x i j| ≤
      lipschitz B (einstein i j)*max e (16*B*B*e)+|κ| * d := by
  unfold einsteinResidual
  rw [show geometricEinstein m mi x i j-κ*T x i j =
    (geometricEinstein m mi x i j-geometricEinstein q qi x i j) -
      κ*(T x i j-S x i j) by rw [hS i j]; ring]
  calc
    |geometricEinstein m mi x i j-geometricEinstein q qi x i j -
        κ*(T x i j-S x i j)| ≤
          |geometricEinstein m mi x i j-geometricEinstein q qi x i j| +
            |κ*(T x i j-S x i j)| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le
        (geometricEinstein m mi x i j-geometricEinstein q qi x i j)
        (-(κ*(T x i j-S x i j)))
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add
        (geometric_einstein_stability m mi q qi x B e hB he hm hq hmr hqr hx hy h i j)
        (mul_le_mul_of_nonneg_left (hT i j) (abs_nonneg κ))

theorem max_error_linear (B e : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e) :
    max e (16*B*B*e) ≤ (1+16*B*B)*e := by
  apply max_le
  · have h : 0 ≤ 16*B*B*e := by positivity
    linarith
  · linarith

theorem real_limit_from_absolute_error (f : ℕ → ℝ) (a C : ℝ) (e : ℕ → ℝ)
    (hel : Tendsto e atTop (𝓝 0)) (hb : ∀ n, |f n-a| ≤ C*e n) :
    Tendsto f atTop (𝓝 a) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun n => C * e n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => C) atTop (𝓝 C)).mul hel)
  apply squeeze_zero_norm _ hzero
  intro n
  simpa only [Real.norm_eq_abs, abs_abs] using hb n

/-- True componentwise limit of the differential Einstein tensor;
only the metric and its first two derivatives must converge. Uniform
regular inverse bounds and exact pointwise inverse identities pay the
inverse slots. -/
theorem geometric_einstein_limit (m mi : ℕ → Point → Mat)
    (q qi : Point → Mat) (x : Point) (B : ℝ) (hB : 0 ≤ B)
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hel : Tendsto e atTop (𝓝 0))
    (hm : ∀ n, inverseField (m n) (mi n)) (hq : inverseField q qi)
    (hmr : ∀ n, FieldRegular (m n) (mi n) x) (hqr : FieldRegular q qi x)
    (hx : ∀ n s, |fieldJet (m n) (mi n) x s| ≤ B)
    (hy : ∀ s, |fieldJet q qi x s| ≤ B)
    (h : ∀ n, nonInverseClose (fieldJet (m n) (mi n) x) (fieldJet q qi x) (e n))
    (i j : I) :
    Tendsto (fun n => geometricEinstein (m n) (mi n) x i j) atTop
      (𝓝 (geometricEinstein q qi x i j)) := by
  let C : ℝ := lipschitz B (einstein i j)*(1+16*B*B)
  apply real_limit_from_absolute_error
    (fun n => geometricEinstein (m n) (mi n) x i j)
    (geometricEinstein q qi x i j) C e hel
  intro n
  calc
    |geometricEinstein (m n) (mi n) x i j-geometricEinstein q qi x i j| ≤
      lipschitz B (einstein i j)*max (e n) (16*B*B*e n) :=
        geometric_einstein_stability (m n) (mi n) q qi x B (e n) hB (he n)
          (hm n) hq (hmr n) hqr (hx n) hy (h n) i j
    _ ≤ lipschitz B (einstein i j)*((1+16*B*B)*e n) :=
        mul_le_mul_of_nonneg_left (max_error_linear B (e n) hB (he n))
          (lipschitz_nonneg B hB _)
    _ = C*e n := by dsimp [C]; ring

/-- Actual spatial-frame electric Weyl component in a synchronous chart
whose timelike normal is coordinate 0. v is a supplied real frame vector. -/
noncomputable def tidal (m mi : Point → Mat) (x : Point) (v : I → ℝ) : ℝ :=
  sumR (fun i => sumR (fun j => v i*v j*geometricWeyl m mi x i 0 j 0))

theorem sumR_mono (f g : I → ℝ) (h : ∀ i, f i ≤ g i) :
    sumR f ≤ sumR g := by
  unfold sumR
  linarith [h 0,h 1,h 2,h 3]

theorem abs_nested_sum_diff (f g : I → I → ℝ) :
    |sumR (fun i => sumR (f i))-sumR (fun i => sumR (g i))| ≤
       sumR (fun i => sumR (fun j => |f i j-g i j|)) := by
  rw [show sumR (fun i => sumR (f i))-sumR (fun i => sumR (g i)) =
       sumR (fun i => sumR (fun j => f i j-g i j)) by unfold sumR; ring]
  exact (abs_sumR _).trans (sumR_mono _ _ (fun i => abs_sumR _))

theorem triple_product_error (a b c a' b' c' P D E M : ℝ)
    (hP : 0 ≤ P) (hD : 0 ≤ D)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (ha' : |a'| ≤ P) (hb' : |b'| ≤ P)
    (hc : |c'| ≤ M) (hda : |a-a'| ≤ D) (hdb : |b-b'| ≤ D)
    (hdc : |c-c'| ≤ E) (hE : 0 ≤ E) :
    |a*b*c-a'*b'*c'| ≤ P*P*E+2*P*D*M := by
  have hab : |a*b-a'*b'| ≤ 2*P*D := by
    rw [show a*b-a'*b' = (a-a')*b+a'*(b-b') by ring]
    calc
      |(a-a')*b+a'*(b-b')| ≤ |(a-a')*b|+|a'*(b-b')| := abs_add_le _ _
      _ ≤ D*P + P*D := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hda hb (abs_nonneg _) hD)
          (mul_le_mul ha' hdb (abs_nonneg _) hP)
      _ = _ := by ring
  rw [show a*b*c-a'*b'*c' = (a*b)*(c-c')+(a*b-a'*b')*c' by ring]
  calc
    |a*b*(c-c')+(a*b-a'*b')*c'| ≤
      |a*b*(c-c')|+|(a*b-a'*b')*c'| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add
        (mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hP) hdc
          (abs_nonneg _) (mul_nonneg hP hP))
        (mul_le_mul hab hc (abs_nonneg _) (by positivity))

/-- Actual frame measurement errors propagate to the full electric
curvature contraction. v,w may be obtained by a separate genuine
parallel-frame ODE; no exact agreement of the measured frames is assumed. -/
theorem tidal_stability (m mi q qi : Point → Mat) (x : Point)
    (v w : I → ℝ) (B e P d : ℝ) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hP : 0 ≤ P) (hd : 0 ≤ d)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hmr : FieldRegular m mi x) (hqr : FieldRegular q qi x)
    (hx : ∀ s, |fieldJet m mi x s| ≤ B)
    (hy : ∀ s, |fieldJet q qi x s| ≤ B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet q qi x) e)
    (hv : ∀ i, |v i| ≤ P) (hw : ∀ i, |w i| ≤ P)
    (hvw : ∀ i, |v i-w i| ≤ d) :
    |tidal m mi x v-tidal q qi x w| ≤
      sumR (fun i => sumR (fun j =>
        P*P*(lipschitz B (weyl i 0 j 0)*max e (16*B*B*e)) +
          2*P*d*bound B (weyl i 0 j 0))) := by
  unfold tidal
  apply (abs_nested_sum_diff _ _).trans
  apply sumR_mono
  intro i
  apply sumR_mono
  intro j
  apply triple_product_error _ _ _ _ _ _ P d _ _ hP hd
    (hv i) (hv j) (hw i) (hw j)
  · rw [geometric_weyl_eq q qi x hq hqr]
    exact eval_bound B hB _ hy _
  · exact hvw i
  · exact hvw j
  · exact geometric_weyl_stability m mi q qi x B e hB he hm hq hmr hqr hx hy h i 0 j 0
  · exact mul_nonneg (lipschitz_nonneg B hB _) (he.trans (le_max_left _ _))

#print axioms geometric_weyl_eq
#print axioms measured_residual_bound
#print axioms geometric_einstein_limit
#print axioms tidal_stability
end
end LQG.Geometry.FourDimensionalMetricJet
