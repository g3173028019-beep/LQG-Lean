import LQG.Geometry.HLLMetricMollification

/-! §7 original Gaussian current/Weyl/Regge note: independent direct
whole-time mass/current measurements, their actual C¹ convolution,
conservation test, and independently transported stress comparison. -/
namespace LQG.Geometry.FourDimensionalMetricJet
open MeasureTheory Set Filter
open scoped Convolution Topology ContDiff
noncomputable section

def directMass (read k : Point→ℝ) (h : ℝ) : Point→ℝ :=
  conv read (kernel (h^2) k)

def directCurrent (read : Current) (k : Point→ℝ) (h : ℝ) : Current :=
  fun x j=>directMass (fun y=>read y j) k h x

/-- The actual measured mass bins with the original h⁸ value error
and h² kernel have the C¹ derivative budget used in the note. -/
theorem directMass_C1 (read ref k : Point→ℝ) (h C K L : ℝ) (x : Point)
    (a : I) (hh : 0<h) (hh1 : h≤1) (hC : 0≤C) (hK : 0≤K) (hL : 0≤L)
    (hr : LocallyIntegrable read volume)
    (hf : ContDiff ℝ ∞ ref) (hF : HasCompactSupport ref)
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hpos : ∀ y, 0≤k y) (hunit : ∫ y,k y=1)
    (hsupport : ∀ y,k y≠0→‖y‖≤1)
    (hdata : ∀ y,|read y-ref y|≤C*h^8)
    (hd : ∀ as : List I, as.length≤1→∀ y, ‖fderiv ℝ (iterD as ref) y‖≤L)
    (hL1 : ∀ as : List I, as.length≤1→(∫ y,|iterD as k y|)≤K) :
    |directMass read k h x-ref x|≤(C*K+L)*h^2 ∧
    |pd (directMass read k h) a x-pd ref a x|≤(C*K+L)*h^2 := by
  constructor
  · exact HLL_reconstructed_rate [] h C K L read ref k x hh hh1 hC hK hL hr hf hF
      hk hkc hpos hunit hsupport hdata (hd [] (by simp)) (hL1 [] (by simp)) (by simp)
  · exact HLL_reconstructed_rate [a] h C K L read ref k x hh hh1 hC hK hL hr hf hF
      hk hkc hpos hunit hsupport hdata (hd [a] (by simp)) (hL1 [a] (by simp)) (by simp)

/-- When evaluating an instantaneous spatial divergence, freeze only
the sample time, never a later time-dependent record at launch. -/
def freeze (t : ℝ) (J : Current) : Current := fun y=>J (atTime t y)
def directDivergence (mi : Point→Mat) (J : Current) (x : Point) : ℝ :=
  sumSp (fun i=>sumSp (fun j=>pd (fun y=>mi y i j*J y j) i x))

theorem freeze_launch (t : ℝ) (J : Current) (x : Point) :
    launch (freeze t J) x=J (atTime t x) := by
  unfold launch freeze
  apply congrArg J
  funext j
  change (if j=0 then t else if j=0 then 0 else x j)=(if j=0 then t else x j)
  by_cases hj : j=0 <;> simp [hj]

theorem freeze_line_spatial (x : Point) (a : I) (ha : a≠0) (u : ℝ) :
    atTime (x 0) (line x a u)=line x a u := by
  funext j
  by_cases hj : j=0
  · subst j
    simp [atTime,line,Ne.symm ha]
  · simp [atTime,hj]

theorem freeze_line_time (x : Point) (u : ℝ) :
    atTime (x 0) (line x 0 u)=x := by
  funext j
  by_cases hj : j=0
  · subst j
    simp [atTime]
  · simp [atTime,line,hj]

theorem freeze_pd (J : Current) (x : Point) (a j : I) (ha : a≠0) :
    pd (fun y=>launch (freeze (x 0) J) y j) a x = pd (fun y=>J y j) a x := by
  unfold pd
  congr 1
  funext u
  change launch (freeze (x 0) J) (line x a u) j=J (line x a u) j
  rw [freeze_launch,freeze_line_spatial x a ha]

theorem freeze_regular (J : Current) (x : Point)
    (hJ : ∀ a j, HasDerivAt (fun u=>J (line x a u) j) (pd (fun y=>J y j) a x) 0) :
    CurrentRegular (freeze (x 0) J) x := by
  intro a j
  by_cases ha : a=0
  · subst a
    have he : (fun u=>launch (freeze (x 0) J) (line x 0 u) j)=(fun _ : ℝ =>J x j) := by
      funext u
      rw [freeze_launch,freeze_line_time]
    rw [he,pd,he,deriv_const]
    exact hasDerivAt_const _ _
  · rw [freeze_pd J x a j ha]
    have he : (fun u=>launch (freeze (x 0) J) (line x a u) j)=(fun u=>J (line x a u) j) := by
      funext u
      rw [freeze_launch,freeze_line_spatial x a ha]
    rw [he]
    exact hJ a j

theorem divergence_freeze (mi : Point→Mat) (J : Current) (x : Point) :
    divergence mi (freeze (x 0) J) x=directDivergence mi J x := by
  have h₁ (a j : I) (ha : a≠0) :
      pd (fun y=>mi y a j*launch (freeze (x 0) J) y j) a x =
      pd (fun y=>mi y a j*J y j) a x := by
    unfold pd
    congr 1
    funext u
    change mi (line x a u) a j*launch (freeze (x 0) J) (line x a u) j =
      mi (line x a u) a j*J (line x a u) j
    rw [freeze_launch,freeze_line_spatial x a ha]
  unfold divergence directDivergence sumSp
  simp only [h₁ 1 _ (by decide),h₁ 2 _ (by decide),h₁ 3 _ (by decide)]

theorem freeze_pd_time (J : Current) (x : Point) (j : I) :
    pd (fun y=>launch (freeze (x 0) J) y j) 0 x=0 := by
  unfold pd
  have he : (fun u=>launch (freeze (x 0) J) (line x 0 u) j)=(fun _ : ℝ =>J x j) := by
    funext u
    rw [freeze_launch,freeze_line_time]
  rw [he,deriv_const]

/-- The direct derivative conservation test is proved from the actual
whole-time C¹ error, not inferred from a total mass expectation.
The reference Einstein-dust solution provides its exact conservation. -/
theorem direct_conservation (m mi q qi : Point→Mat) (J L : Current)
    (e f : Point→ℝ) (x : Point) (B C δ η : ℝ)
    (hB : 0≤B) (hC : 0≤C) (hδ : 0≤δ) (hη : 0≤η)
    (hm : inverseField m mi) (hq : inverseField q qi)
    (hmr : FieldRegular m mi x) (hqr : FieldRegular q qi x)
    (hJr : ∀ a j, HasDerivAt (fun u=>J (line x a u) j) (pd (fun y=>J y j) a x) 0)
    (hLr : ∀ a j, HasDerivAt (fun u=>L (line x a u) j) (pd (fun y=>L y j) a x) 0)
    (hx : ∀ s,|fieldJet m mi x s|≤B) (hy : ∀ s,|fieldJet q qi x s|≤B)
    (h : nonInverseClose (fieldJet m mi x) (fieldJet q qi x) δ)
    (hJ : ∀ j,|J x j|≤C) (hdJ : ∀ a j,|pd (fun y=>J y j) a x|≤C)
    (hJL : ∀ j,|J x j-L x j|≤η)
    (hdJL : ∀ a j,|pd (fun y=>J y j) a x-pd (fun y=>L y j) a x|≤η)
    (hE : |pd e 0 x-pd f 0 x|≤η)
    (hcon : pd f 0 x+directDivergence qi L x=0)
    (hstat : ∀ j,pd (fun y=>L y j) 0 x=0) :
    (∀ j,|pd (fun y=>J y j) 0 x|≤η) ∧
      |pd e 0 x+directDivergence mi J x|≤η+divError B C δ η := by
  constructor
  · intro j
    simpa only [hstat j,sub_zero] using hdJL 0 j
  · have hD := divergence_stability m mi q qi (freeze (x 0) J) (freeze (x 0) L) x
      B C δ η hB hC hδ hη hm hq hmr hqr (freeze_regular J x hJr) (freeze_regular L x hLr)
      hx hy h
      (fun j => by rw [freeze_launch,atTime_self]; exact hJ j)
      (fun a j => by by_cases ha:a=0
                     · subst a; rw [freeze_pd_time,abs_zero]; exact hC
                     · rw [freeze_pd _ _ _ _ ha]; exact hdJ a j)
      (fun j => by simp only [freeze_launch,atTime_self]; exact hJL j)
      (fun a j => by by_cases ha:a=0
                     · subst a; rw [freeze_pd_time,freeze_pd_time,sub_self,abs_zero]; exact hη
                     · rw [freeze_pd _ _ _ _ ha,freeze_pd _ _ _ _ ha]; exact hdJL a j)
    rw [divergence_freeze,divergence_freeze] at hD
    have hh : pd e 0 x+directDivergence mi J x =
      (pd e 0 x-pd f 0 x)+(directDivergence mi J x-directDivergence qi L x) := by linarith
    rw [hh]
    exact (abs_add_le _ _).trans (add_le_add hE hD)

/-- The separate whole-time measured stress, independent of the
forward launch-only transport and of the reconstructed Einstein tensor. -/
def directStress (m : Point→Mat) (J : Current) (e : Point→ℝ) (x : Point) : Mat :=
  fun i j => if i=0 then
    if j=0 then e x/properDensity m x else -J x j/properDensity m x
    else if j=0 then -J x i/properDensity m x else 0

theorem direct_stress_error (m q : Point→Mat) (J L : Current) (e f : Point→ℝ) (x : Point)
    (de dj dv M C r : ℝ)
    (hde : 0≤de) (hdj : 0≤dj) (hdv : 0≤dv) (hM : 0≤M) (hC : 0≤C)
    (hr : 0<r) (hm : r≤properDensity m x) (hq : r≤properDensity q x)
    (hvol : |properDensity m x-properDensity q x|≤dv)
    (he : |e x-f x|≤de) (hf : |f x|≤M)
    (hJ : ∀ j,|J x j-L x j|≤dj) (hL : ∀ j,|L x j|≤C) (i j : I) :
    |directStress m J e x i j-directStress q L f x i j|≤
      max (de/r+M*(dv/(r*r))) (dj/r+C*(dv/(r*r))) := by
  by_cases hi : i=0 <;> by_cases hj : j=0
  · simp only [directStress,hi,hj,↓reduceIte]
    exact (quotient_error _ _ _ _ de dv M r hde hdv hr hm hq he hf hvol).trans (le_max_left _ _)
  · simp only [directStress,hi,hj,↓reduceIte,neg_div,neg_sub_neg,abs_sub_comm]
    exact (quotient_error _ _ _ _ dj dv C r hdj hdv hr hm hq (hJ j) (hL j) hvol).trans (le_max_right _ _)
  · simp only [directStress,hi,hj,↓reduceIte,neg_div,neg_sub_neg,abs_sub_comm]
    exact (quotient_error _ _ _ _ dj dv C r hdj hdv hr hm hq (hJ i) (hL i) hvol).trans (le_max_right _ _)
  · simp only [directStress,hi,hj,↓reduceIte,sub_self,abs_zero]
    exact (by positivity : 0≤de/r+M*(dv/(r*r))).trans (le_max_left _ _)

#print axioms directMass_C1
#print axioms divergence_freeze
#print axioms direct_conservation
#print axioms direct_stress_error
end
end LQG.Geometry.FourDimensionalMetricJet
