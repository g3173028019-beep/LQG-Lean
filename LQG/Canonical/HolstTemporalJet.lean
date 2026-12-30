import LQG.Canonical.TemporalLorentzMultiplier

/-! Temporal variations are evaluated using the same four-form and its
already checked Legendre derivative. Spatial curvature does not change;
the packed change of temporal curvature matches the exact velocity jet. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def multiplierForm (Γ K : Form1) (ξ θ : Field) (α : ℝ) (x : V3) (a : Coord) :=
  -covDerivative Γ ξ x a-K a x ⨯₃ θ x+
   α • (-covDerivative Γ θ x a+K a x ⨯₃ ξ x)

theorem multiplier_affine (W : Conn) (Z : V→End) (t : ℝ) (x : V3) (u : V) (p : FiberForm) (s α : ℝ)
    (hw : ∀ i,DifferentiableAt ℝ (W i) (slice t x)) (hZ : DifferentiableAt ℝ Z (slice t x))
    (hs : MetricConnectionAt W (slice t x)) (hz : isLorentz (Z (slice t x))) :
    actionValue α (timeGauge u p) (timeW W Z s) (slice t x)=
    actionValue α (timeGauge u p) W (slice t x)+s*fiberPair (fiberFlux p)
      (multiplierForm (intrinsicSlice W t) (extrinsicSlice W t) (testB Z t) (testR Z t) α x) := by
  let y:=slice t x
  let X:=fun a=>pack (timeRate W Z y a)
  have td (a : Idx) (ha:a≠0) : pack (curv (timeW W Z s) 0 a y)=pack (curv (varyW W y X s) 0 a y) := by
    rw [timeW_temporal W Z s y a ha (hw 0) hZ,curv_temporal_shift W y X s hw a ha,
      pack_add,pack_add,pack_smul,pack_smul,pack_endOf]
  have sd (a b : Idx) (ha:a≠0) (hb:b≠0) : pack (curv (timeW W Z s) a b y)=pack (curv (varyW W y X s) a b y) := by
    rw [timeW_spatial W Z s y a b ha hb,curv_spatial_unchanged W y X s hw a b ha hb]
  have eq : actionValue α (timeGauge u p) (timeW W Z s) y=actionValue α (timeGauge u p) (varyW W y X s) y := by
    simp only [actionValue,fourDensity,sd 2 3 (by decide) (by decide),sd 1 3 (by decide) (by decide),
      sd 1 2 (by decide) (by decide),td 1 (by decide),td 2 (by decide),td 3 (by decide)]
  rw [eq,action_affine_velocity W y u p X s α hw]
  have m (a : Coord) : velK X a+α • velG X a=
      multiplierForm (intrinsicSlice W t) (extrinsicSlice W t) (testB Z t) (testR Z t) α x a := by
    have z:=projected_rate W Z t x a hs hz hZ
    change (pack (timeRate W Z (slice t x) a.succ)).1+α • (pack (timeRate W Z (slice t x) a.succ)).2=_
    rw [z]; rfl
  simp_rw [m]; rfl

theorem multiplier_jet (W : Conn) (Z : V→End) (t : ℝ) (x : V3) (u : V) (p : FiberForm) (α : ℝ)
    (hw : ∀ i,DifferentiableAt ℝ (W i) (slice t x)) (hZ : DifferentiableAt ℝ Z (slice t x))
    (hs : MetricConnectionAt W (slice t x)) (hz : isLorentz (Z (slice t x))) :
    HasDerivAt (fun s : ℝ=>actionValue α (timeGauge u p) (timeW W Z s) (slice t x))
      (fiberPair (fiberFlux p) (multiplierForm (intrinsicSlice W t) (extrinsicSlice W t) (testB Z t) (testR Z t) α x)) 0 := by
  simp_rw [fun s=>multiplier_affine W Z t x u p s α hw hZ hs hz]
  simpa using (hasDerivAt_const (0:ℝ) (actionValue α (timeGauge u p) W (slice t x))).fun_add
    ((hasDerivAt_id (0:ℝ)).mul_const (fiberPair (fiberFlux p) (multiplierForm (intrinsicSlice W t) (extrinsicSlice W t) (testB Z t) (testR Z t) α x)))

#print axioms multiplier_jet
end
end LQG.Canonical.Cartan4
