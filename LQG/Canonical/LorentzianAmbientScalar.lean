import LQG.Canonical.SpatialSlice
import LQG.Canonical.LorentzianRegulator

/-! On any actual restricted Lorentz connection, the extra K∧K term
removes precisely the non-spacetime part of the real Barbero curvature.
For a flat ambient spatial curvature the Euclidean density need not
vanish at all: the signed second elementary symmetric function of K
is left over.  This is classical and does not assume a quantum
Lorentzian off-shell algebra.  Barbero, gr-qc/9410014 eq. (8);
Samuel, gr-qc/0005095, flat spacetime on nonflat slices. -/
namespace LQG.Canonical.Cartan4
noncomputable section
open Matrix LQG.Canonical.Plaquette
theorem ambient_lor (W:Conn) (t:ℝ) (x:V3) (γ:ℝ) (a b:Coord)
    (hw:∀i,DifferentiableAt ℝ (W i) (slice t x)) (hs:MetricConnectionAt W (slice t x)):
    lorCurvature (intrinsicSlice W t) (extrinsicSlice W t) x γ a b =
      (pack (curv W a.succ b.succ (slice t x))).2+γ • (pack (curv W a.succ b.succ (slice t x))).1:=by
  rw [lorCurvature_split (intrinsicSlice W t) (extrinsicSlice W t) x γ (slice_regular spinCLM W t x hw) (slice_regular boostCLM W t x hw) a b,
    space_curvature W t x a b hw hs];simpa only [sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
theorem ambient_scalar (W:Conn) (t:ℝ) (x:V3) (e:Form1) (κ γ:ℝ)
    (hw:∀i,DifferentiableAt ℝ (W i) (slice t x)) (hs:MetricConnectionAt W (slice t x)):
    holstDensity (intrinsicSlice W t) e (extrinsicSlice W t) κ γ x=
    (∑ a,∑ b,(triadAt e x a ⨯₃ triadAt e x b) ⬝ᵥ
      ((pack (curv W a.succ b.succ (slice t x))).2+γ • (pack (curv W a.succ b.succ (slice t x))).1))/
       (2*κ*fiberVolume (triadAt e x)):=by
  simp only [holstDensity,scalarNumerator,ambient_lor W t x γ _ _ hw hs]
theorem flat_split (W:Conn) (t:ℝ) (x:V3) (e:Form1) (κ γ:ℝ)
    (hw:∀i,DifferentiableAt ℝ (W i) (slice t x)) (hs:MetricConnectionAt W (slice t x))
    (hflat:∀a b:Coord,curv W a.succ b.succ (slice t x)=0)
    (hp:0<fiberDet (fun i=>e i x)) (hk:κ≠0):
    holstDensity (intrinsicSlice W t) e (extrinsicSlice W t) κ γ x=0 ∧
    euclidDensity κ e (connection (intrinsicSlice W t) (extrinsicSlice W t) γ) x=
    (1+γ^2)/κ*cyclicPair (fun i=>e i x) (fun a b=>extrinsicSlice W t a x ⨯₃ extrinsicSlice W t b x):=by
  have z:pack 0=0:=map_zero packCLM
  have h:holstDensity (intrinsicSlice W t) e (extrinsicSlice W t) κ γ x=0:=by
    rw [ambient_scalar W t x e κ γ hw hs];simp [hflat,z]
  refine ⟨h,?_⟩
  rw [holstDensity_split _ _ _ _ _ _ hp hk] at h;exact sub_eq_zero.mp h
#print axioms ambient_lor
#print axioms flat_split
end
end LQG.Canonical.Cartan4
