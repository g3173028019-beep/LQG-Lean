import LQG.Canonical.HolonomyVolumeEdge

/-! Fundamental trace regularization of the classical Euclidean scalar density.
There are three side lengths; no shared shrink rate is imposed. Each face is
paired with the variation of its complementary edge along the volume flow.
This is a local smooth classical limit, not convergence of a graph-changing
quantum Hamiltonian on the Ashtekar–Lewandowski Hilbert space. -/
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph Matrix Filter Topology
noncomputable section

def tracePair (A B : M2) : ℝ := -2*(A*B).trace.re

theorem tracePair_hat (u v : V3) : tracePair (hat u) (hat v)=u ⬝ᵥ v := by
  simp [tracePair,hat,LQG.Kinematics.Graph.SpinAxis.pairMat,Matrix.trace,Matrix.mul_apply,
    Fin.sum_univ_two,vec3_dotProduct,Complex.mul_re,Complex.mul_im]; ring

theorem tracePair_continuous : Continuous (fun p:M2×M2=>tracePair p.1 p.2) :=
  continuous_const.mul (Complex.continuous_re.comp (continuous_fst.matrix_mul continuous_snd).matrix_trace)

structure RegulatorCell (e A : Form1) (κ γ : ℝ) (x : V3) where
  face : Coord→Coord→EdgePair
  edge : Coord→VaryEdge
  alongH : ∀ a b p, mx (mat (face a b).h) p=
    mat (face a b).h p*patchComponent A x a b a p
  alongV : ∀ a b p, my (mat (face a b).v) p=
    mat (face a b).v p*patchComponent A x a b b p
  alongEdge : ∀ a p, mx (mat (edge a).edge) p=mat (edge a).edge p *
    hat (A a (coordLine x a p.1)+p.2 • volFlow κ γ e a (coordLine x a p.1))

variable {e A : Form1} {κ γ : ℝ} {x : V3}
def cellTrace (C : RegulatorCell e A κ γ x) (a b c : Coord) (r : V3) : ℝ :=
  tracePair ((r c)⁻¹ • rightResponse (C.edge c) (r c))
    (areaQuotient (mat (box (C.face a b))) (r a,r b))

def cellEuclid (C : RegulatorCell e A κ γ x) (r : V3) : ℝ :=
  2/(κ^2*γ)*(cellTrace C 1 2 0 r+cellTrace C 2 0 1 r+cellTrace C 0 1 2 r)

private theorem face_net {T : Type*} {l : Filter T} {s t : T→ℝ}
    (hs : Tendsto s l (𝓝[≠] (0:ℝ))) (ht : Tendsto t l (𝓝[≠] (0:ℝ))) :
    Tendsto (fun u=>(s u,t u)) l (𝓝[nonzeroArea] (0,0)) := by
  rw [tendsto_nhdsWithin_iff] at hs ht ⊢
  exact ⟨hs.1.prodMk_nhds ht.1,hs.2.and ht.2⟩

theorem cell_trace_limit (C : RegulatorCell e A κ γ x) (a b c : Coord)
    (hd : 0<fiberDet (fun i=>e i x)) (hA : ChartRegular A x)
    {T : Type*} {l : Filter T} (r : T→V3) (hr : ∀ a, Tendsto (fun z=>r z a) l (𝓝[≠] (0:ℝ))) :
    Tendsto (fun z=>cellTrace C a b c (r z)) l (𝓝 ((κ*γ/2)*(e c x ⬝ᵥ curvature A x a b))) := by
  have hE := (edge_volume_limit (C.edge c) e A κ γ x c hd (C.alongEdge c)).comp (hr c)
  have hF := (patch_curvature_area (C.face a b) A x a b hA (C.alongH a b) (C.alongV a b)).comp
    (face_net (hr a) (hr b))
  have h := (tracePair_continuous.tendsto _).comp (hE.prodMk_nhds hF)
  have z : tracePair ((κ*γ/2) • hat (e c x)) (hat (curvature A x a b))=
      (κ*γ/2)*(e c x ⬝ᵥ curvature A x a b) := by
    rw [←hat_smul,tracePair_hat,smul_dotProduct,smul_eq_mul]
  simpa only [Function.comp_def,z,cellTrace] using h

/-- Three independently shrinking nonzero sides. No discretized equations of
motion and no Poisson bracket for the *quantum* constraint enter. -/
theorem euclidean_regulator_limit (C : RegulatorCell e A κ γ x)
    (hd : 0<fiberDet (fun i=>e i x)) (hA : ChartRegular A x) (hκ : κ≠0) (hγ : γ≠0)
    {T : Type*} {l : Filter T} (r : T→V3) (hr : ∀ a, Tendsto (fun z=>r z a) l (𝓝[≠] (0:ℝ))) :
    Tendsto (fun z=> cellEuclid C (r z)) l (𝓝 (euclidDensity κ e A x)) := by
  have t := cell_trace_limit C (hd:=hd) (hA:=hA) (r:=r) (hr:=hr)
  have h := ((t 1 2 0).add (t 2 0 1) |>.add (t 0 1 2)).const_mul (2/(κ^2*γ))
  convert h using 2
  · rfl
  unfold euclidDensity triadAt
  rw [triadContract_coframe _ _ (curvature_antisymm A x),volume_cofactor,abs_of_pos hd]
  unfold cyclicPair
  field_simp [hκ,hγ,hd.ne']
  <;> ring

#print axioms tracePair_hat
#print axioms euclidean_regulator_limit
end
end LQG.Canonical.Plaquette
