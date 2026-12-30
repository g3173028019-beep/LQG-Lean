import LQG.Phenomenology.SolvableClockWeightedModes
import LQG.Phenomenology.SolvableClockPeakRange

/-! # Physical scalar clock from the one static spectral completeness fact
The positive-frequency unitary is constructed by transporting actual
phase multiplication through the proven orthonormal mode family. Only
the density of the published static family is left here as input;
no time-dependent transition, group law, continuity or scattering is
assumed in this construction. -/
namespace LQG.Phenomenology.ClockReturn.Spectral
open LQG.Phenomenology.ClockReturn.Dilution LQG.Phenomenology.QuantumDensity
open Complex Real MeasureTheory Set Submodule
open scoped Topology InnerProductSpace
noncomputable section

def CompleteModes:Prop:=⊤≤(span ℂ (range eigenmode)).topologicalClosure

def physicalBasis (h:CompleteModes):HilbertBasis ℕ ℂ Spe:=HilbertBasis.mk modes_orthonormal h

theorem basis_mode (h:CompleteModes)(i:ℕ):physicalBasis h i=eigenmode i:=congrFun (HilbertBasis.coe_mk modes_orthonormal h) i

def transported (h:CompleteModes)(s:ℝ):Hilb→ₗᵢ[ℂ]Hilb:=
  (physicalBasis h).repr.toLinearIsometry.comp ((twist s).comp (physicalBasis h).repr.symm.toLinearIsometry)

theorem transported_eq (h:CompleteModes)(s:ℝ)(f:Hilb):transported h s f=(physicalBasis h).repr (twist s ((physicalBasis h).repr.symm f)):=rfl

def physicalClock (h:CompleteModes):PhysicalClock where
  evolve:=transported h
  matrix s i j:=by
    rw [transported_eq,(physicalBasis h).repr_apply_apply]
    have he:(physicalBasis h).repr (physicalBasis h i)=eye i:=(physicalBasis h).repr_self i
    have hi:(physicalBasis h).repr.symm (eye i)=eigenmode i:=by rw [←he,LinearIsometryEquiv.symm_apply_apply,basis_mode]
    rw [hi,basis_mode,exact_row]

theorem physical_group (h:CompleteModes):ClockGroup (physicalClock h):=by
  intro s t f;change transported h s (transported h t f)=transported h (s+t) f
  simp only [transported_eq,LinearIsometryEquiv.symm_apply_apply,twist_add]

theorem physical_peak_range (h:CompleteModes):peak (physicalClock h) '' (Metric.sphere 0 1)=Ioo 0 1:=exact_peak_range (physical_group h)

end
end LQG.Phenomenology.ClockReturn.Spectral
#print axioms LQG.Phenomenology.ClockReturn.Spectral.physical_group
#print axioms LQG.Phenomenology.ClockReturn.Spectral.physical_peak_range
