import LQG.Canonical.EuclideanRegulator
import LQG.Canonical.ThiemannDouble

/-! The extra Lorentzian piece uses two independent right-trivialized open
edge variations along the *represented* double-bracket vector κγ³K. The
weak justification for that vector is in ThiemannDouble.tested_double_bracket;
the following computes its actual smooth regulator once edge solutions exist.
It does not replace the Lorentzian term by the Euclidean Wilson face. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix Filter Topology
noncomputable section

def mCom (B C : M2) := B*C-C*B

structure LorentzCell (Γ e K : Form1) (κ γ : ℝ) (x : V3)
    extends RegulatorCell e (connection Γ K γ) κ γ x where
  outer : Coord→VaryEdge
  outerODE : ∀ a p, mx (mat (outer a).edge) p = mat (outer a).edge p *
    hat ((connection Γ K γ) a (coordLine x a p.1) + p.2 • ((κ*γ^3) • K a (coordLine x a p.1)))

variable {Γ e K : Form1} {κ γ : ℝ} {x : V3}

def Kterm (C : LorentzCell Γ e K κ γ x) (a b c : Coord) (r : V3) : ℝ :=
  tracePair ((r c)⁻¹ • rightResponse (C.edge c) (r c))
    (mCom ((r a)⁻¹ • rightResponse (C.outer a) (r a)) ((r b)⁻¹ • rightResponse (C.outer b) (r b)))

theorem outer_limit (C : LorentzCell Γ e K κ γ x) (a : Coord) :
    Tendsto (fun r:ℝ=>r⁻¹ • rightResponse (C.outer a) r) (𝓝[≠] (0:ℝ))
      (𝓝 ((κ*γ^3) • hat (K a x))) := by
  have d (t : ℝ) := C.outerODE a (0,t)
  simp only [mat,(C.outer a).initial,OneMemClass.coe_one,one_mul,coordLine_zero] at d
  simpa only [hat_smul] using response_over_length _ _ _ d

theorem Kterm_limit (C : LorentzCell Γ e K κ γ x) (a b c : Coord) (hd : 0<fiberDet (fun i=>e i x))
    {T : Type*} {l : Filter T} (r : T→V3) (hr : ∀ a,Tendsto (fun z=>r z a) l (𝓝[≠] (0:ℝ))) :
    Tendsto (fun z=>Kterm C a b c (r z)) l
      (𝓝 ((κ*γ/2)*(κ*γ^3)^2*(e c x ⬝ᵥ (K a x ⨯₃ K b x)))) := by
  have A:= (outer_limit C a).comp (hr a)
  have B:= (outer_limit C b).comp (hr b)
  have V:= (edge_volume_limit (C.edge c) e (connection Γ K γ) κ γ x c hd (C.alongEdge c)).comp (hr c)
  have P:=(tracePair_continuous.tendsto _).comp (V.prodMk_nhds ((A.mul B).sub (B.mul A)))
  have eq : tracePair ((κ*γ/2) • hat (e c x))
      (mCom ((κ*γ^3) • hat (K a x)) ((κ*γ^3) • hat (K b x))) =
      (κ*γ/2)*(κ*γ^3)^2*(e c x ⬝ᵥ (K a x ⨯₃ K b x)) := by
    unfold mCom
    rw [←hat_smul,←hat_smul,←hat_smul,←hat_cross,tracePair_hat]
    simp only [smul_dotProduct,map_smul,LinearMap.smul_apply,dotProduct_smul,smul_eq_mul]
    ring
  change Tendsto _ l (𝓝 _)
  rw [←eq]
  exact P

def fullRegulator (C : LorentzCell Γ e K κ γ x) (r : V3) : ℝ :=
  cellEuclid C.toRegulatorCell r - (2*(1+γ^2)/(κ^4*γ^7)) *
    (Kterm C 1 2 0 r+Kterm C 2 0 1 r+Kterm C 0 1 2 r)

def holstDensity (Γ e K : Form1) (κ γ : ℝ) (x : V3) : ℝ :=
  scalarNumerator Γ K (triadAt e x) x γ/(2*κ*fiberVolume (triadAt e x))

theorem holstDensity_split (Γ e K : Form1) (κ γ : ℝ) (x : V3)
    (hd : 0<fiberDet (fun i=>e i x)) (hκ : κ≠0) :
    holstDensity Γ e K κ γ x =
      euclidDensity κ e (connection Γ K γ) x - (1+γ^2)/κ *
        cyclicPair (fun i=>e i x) (fun a b=> K a x ⨯₃ K b x) := by
  have anti (a b : Coord) : lorCurvature Γ K x γ a b = -lorCurvature Γ K x γ b a := by
    rw [lorCurvature,lorCurvature,curvature_antisymm (connection Γ K γ) x a b,←cross_anticomm (K a x) (K b x)]
    simp only [smul_neg]; abel
  unfold holstDensity euclidDensity triadAt
  change triadContract (fiberFlux (fun i=>e i x)) (lorCurvature Γ K x γ) / _ = _
  rw [triadContract_coframe _ _ anti,triadContract_coframe _ _ (curvature_antisymm _ _),volume_cofactor,abs_of_pos hd]
  unfold cyclicPair lorCurvature
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  field_simp [hκ,hd.ne'] <;> ring

theorem full_regulator_limit (C : LorentzCell Γ e K κ γ x)
    (hd : 0<fiberDet (fun i=>e i x)) (hcon : ChartRegular (connection Γ K γ) x)
    (hκ : κ≠0) (hγ : γ≠0) {T : Type*} {l : Filter T} (r : T→V3)
    (hr : ∀ a,Tendsto (fun z=>r z a) l (𝓝[≠] (0:ℝ))) :
    Tendsto (fun z=>fullRegulator C (r z)) l (𝓝 (holstDensity Γ e K κ γ x)) := by
  have E:=euclidean_regulator_limit C.toRegulatorCell hd hcon hκ hγ r hr
  have L:=Kterm_limit C (hd:=hd) (r:=r) (hr:=hr)
  have h := E.sub (((L 1 2 0).add (L 2 0 1) |>.add (L 0 1 2)).const_mul (2*(1+γ^2)/(κ^4*γ^7)))
  convert h using 2
  · rfl
  rw [holstDensity_split Γ e K κ γ x hd hκ]; unfold cyclicPair
  field_simp [hκ,hγ]

#print axioms Kterm_limit
#print axioms full_regulator_limit
end
end LQG.Canonical.Plaquette
