import LQG.Canonical.SpatialSlice

/-! In time gauge the spatial Cartan equation in four dimensions supplies
both the torsion-free spatial spin connection and symmetry of extrinsic
curvature. Neither is a new independent postulate in the action bridge. -/
namespace LQG.Canonical.Cartan4
open Matrix
noncomputable section

def inTimeGauge (t : ℝ) (E : EField) (e : Form1) :=
  ∀ a y,E a.succ (slice t y)=spatialLeg (e a y)

theorem slice_tetrad_derivative (E : EField) (e : Form1) (t : ℝ) (x : V3)
    (hg : inTimeGauge t E e) (hE : ∀ i,DifferentiableAt ℝ (E i) (slice t x)) (a b : Coord) :
    pD a.succ (E b.succ) (slice t x)=spatialLeg (dCoord (e b) x a) := by
  have z:=line_jet (hE b.succ) a.succ
  have eq (s : ℝ) : E b.succ (line (slice t x) a.succ s)=spatialLeg (e b (coordLine x a s)) := by
    rw [←slice_line,hg]
  simp_rw [eq] at z
  funext i
  have d:=(hasDerivAt_pi.mp z i).deriv.symm
  fin_cases i <;> simpa [dCoord,spatialLeg] using d

theorem act_on_tangent (L : End) (v : V3) (h : isLorentz L) :
    L (spatialLeg v)=slice (boostCLM L ⬝ᵥ v) (spinCLM L ⨯₃ v) := by
  have eq : L (spatialLeg v) = ((block (pack L))*ᵥ (spatialLeg v)) := by
    change _=endOf (pack L) (spatialLeg v); rw [pack_faithful_lorentz L h]
  rw [eq]
  change _=slice ((pack L).1 ⬝ᵥ v) ((pack L).2 ⨯₃ v)
  funext i; fin_cases i <;>
    norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three,block,spatialLeg,slice,cross_apply,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem spatial_torsion (W : Conn) (E : EField) (e : Form1) (t : ℝ) (x : V3)
    (hg : inTimeGauge t E e) (hE : ∀ i,DifferentiableAt ℝ (E i) (slice t x))
    (hs : MetricConnectionAt W (slice t x)) (a b : Coord) :
    tor W E a.succ b.succ (slice t x)=
      slice (extrinsicSlice W t a x ⬝ᵥ e b x - extrinsicSlice W t b x ⬝ᵥ e a x)
        (covCurl (intrinsicSlice W t) e x a b) := by
  have h₁:=hg a x; have h₂:=hg b x
  simp only [tor,nab,slice_tetrad_derivative E e t x hg hE,h₁,h₂,
    act_on_tangent _ _ (hs a.succ),act_on_tangent _ _ (hs b.succ),covCurl,covDerivative]
  funext i; fin_cases i <;> norm_num [slice,spatialLeg,intrinsicSlice,extrinsicSlice,fieldSlice] <;> ring

theorem gauss_data_from_vacuum (W : Conn) (E : EField) (e : Form1) (t : ℝ)
    (hg : inTimeGauge t E e) (hE : ∀ y i,DifferentiableAt ℝ (E i) (slice t y))
    (hs : ∀ y,MetricConnectionAt W (slice t y))
    (hn : ∀ y,IsUnit (rows (fun i=>E i (slice t y))).det)
    (hc : ∀ y,cartanEq (fun a b=>tor W E a b (slice t y)) (fun a=>E a (slice t y))) :
    (∀ y a b,covCurl (intrinsicSlice W t) e y a b=0) ∧
    (∀ y a b,extrinsicSlice W t a y ⬝ᵥ e b y =extrinsicSlice W t b y ⬝ᵥ e a y) := by
  have hz (y : V3) (a b : Coord) := ((cartan_eq_iff _ _ (hn y) (fun a b=>tor_skew W E a b (slice t y))).mp (hc y)) a.succ b.succ
  have eq (y : V3) (a b : Coord) := (spatial_torsion W E e t y hg (hE y) (hs y) a b).symm.trans (hz y a b)
  constructor
  · intro y a b; funext i
    have z:=congrFun (eq y a b) i.succ
    fin_cases i <;> exact z
  · intro y a b; exact sub_eq_zero.mp (congrFun (eq y a b) 0)

#print axioms gauss_data_from_vacuum
end
end LQG.Canonical.Cartan4
