import LQG.Continuum.WilsonGroup
import LQG.Continuum.HandleTopology
/-! Finite spin projection of a polygonal, orientable surface with independent
Haar pairs for handles and actual plaquette integrations. The Euler dimension
weight is derived from the word, not put into the integrand's genus dependence. -/
noncomputable section
open Real Filter MeasureTheory Polynomial
open scoped Topology
namespace LQG.Continuum.MatrixClass
open LQG.Kinematics.Graph Angular CenterResidue HanFace

/-- A signed real class kernel acts on each quadrature. -/
def liftFaces (l:ℝ) (m:ℕ) (w:ℝ[X]) (N:ℕ) (f:SU2→ℂ) (a:SU2) :=
  (dressedSteps l m w (fun u=>(f u).re) N a:ℂ)+(dressedSteps l m w (fun u=>(f u).im) N a:ℂ)*Complex.I

theorem lifted_entry (l:ℝ) (m:ℕ) (w:ℝ[X]) (N k:ℕ) (i j:Spin.I k) (a:SU2) :
    liftFaces l m w N (fun u=>Spin.D k u i j) a =
      ((rawDressed l m w k^N:ℝ):ℂ)*Spin.D k a i j := by
  have hr := dressed_spectrum l m k N w a i j Complex.reCLM
  have hi := dressed_spectrum l m k N w a i j Complex.imCLM
  change dressedSteps l m w (fun u=>(Spin.D k u i j).re) N a=_ at hr
  change dressedSteps l m w (fun u=>(Spin.D k u i j).im) N a=_ at hi
  unfold liftFaces;rw [hr,hi]
  apply Complex.ext <;> simp <;> ring

theorem handles_scalar (c:ℂ) (g:ℕ) (f:SU2→ℂ) (a:SU2) :
    handles g (fun u=>c*f u) a=c*handles g f a := by
  induction g generalizing a with
  | zero=>rfl
  | succ g ih=>change handle (handles g (fun u=>c*f u)) a=c*handle (handles g f) a
               rw [funext ih,handle_scalar]

def spinDimension (k:ℕ) : ℝ := k+1
def eulerFactor (g k:ℕ) : ℝ := (spinDimension k)^2*((spinDimension k)⁻¹^2)^g

/-- One uncontracted spin layer with a cap, after tracing out its magnetics. -/
def surfaceSector (l:ℝ) (m:ℕ) (w:ℝ[X]) (N g k:ℕ) : ℂ :=
  (k+1:ℂ)*∑ i:Spin.I k,handles g (liftFaces l m w N (fun u=>Spin.D k u i i)) 1

theorem surface_sector_formula (l:ℝ) (m:ℕ) (w:ℝ[X]) (N g k:ℕ) :
    surfaceSector l m w N g k=(((eulerFactor g k)*(rawDressed l m w k)^N:ℝ):ℂ) := by
  have D1 : Spin.D k 1=(1:Matrix (Spin.I k) (Spin.I k) ℂ) :=
     congrArg Subtype.val ((Lightlike.SU2.spinRep k).map_one)
  have hi (i:Spin.I k): handles g (liftFaces l m w N (fun u=>Spin.D k u i i)) 1=
      ((rawDressed l m w k^N:ℝ):ℂ)*((k+1:ℂ)⁻¹^2)^g := by
    rw [funext (lifted_entry l m w N k i i),handles_scalar,handles_entry,D1]
    simp
  unfold surfaceSector
  simp_rw [hi]
  simp [Spin.I,eulerFactor,spinDimension]
  ring

def projectedSurface (l:ℝ) (m:ℕ) (w:ℝ[X]) (N g C:ℕ) :=
  ∑ k∈Finset.range C,surfaceSector l m w N g k

def heatSector (g k:ℕ) (s:ℝ) := eulerFactor g k*exp (-s*((cas k:ℝ)/2))

theorem projected_surface_heat {t:ℝ} (ht:t∈band) (g C:ℕ) {s:ℝ} (hs:0 ≤ s) :
    Tendsto (fun m:ℕ=>projectedSurface (t^3/4) m (wilsonProbe^2) ⌊s*(m:ℝ)⌋₊ g C) atTop
      (𝓝 (∑ k∈Finset.range C,(heatSector g k s:ℂ))) := by
  have h (k:ℕ):Tendsto (fun m:ℕ=>surfaceSector (t^3/4) m (wilsonProbe^2) ⌊s*(m:ℝ)⌋₊ g k)
        atTop (𝓝 (heatSector g k s:ℂ)) := by
    have hz:=(double_wilson_heat ht k hs).const_mul (eulerFactor g k)
    simpa only [surface_sector_formula,heatSector,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hz
  exact tendsto_finsetSum (Finset.range C) (fun k _=>h k)
#print axioms surface_sector_formula
#print axioms projected_surface_heat
end LQG.Continuum.MatrixClass
