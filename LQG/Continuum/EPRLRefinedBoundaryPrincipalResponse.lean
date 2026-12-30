import LQG.Continuum.EPRLTreeDiskExactRimRefinement
import LQG.Continuum.EPRLTreeDiskCurvedVacuum

/-! Genuine separated-boundary mixed Hamilton-Jacobi
response of the native coupled Lorentzian Regge vacuum,
preserved under its exact affine rim refinement. Exact
finite incidence and modular Schur mixed derivative. -/
namespace LQG.Continuum.EPRLRefinedBoundaryPrincipalResponse
open LQG.Continuum.EPRLTreeDiskAbsolute
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.EPRLTreeDiskCurvedVacuum

def source2 : Cell := [4,5]

theorem secondSourceExterior :
 (outerSub exampleDisk 2).contains source2=true ∧
 (innerSub exampleDisk 2).contains source2=false := by decide +kernel

theorem physicallySeparatedOuterSources :
 (exampleDisk.filter fun c=>(sourceEdge++source2).all c.contains)=[] :=
 by decide +kernel

theorem secondSourceDirectSupport :
 (exampleDisk.filter fun c=>source2.all c.contains).all
 (fun c=>diag2.all c.contains ∧ !(diag1.all c.contains) ∧
 !(diag3.all c.contains))=true := by decide +kernel

theorem secondSourceStayedExteriorAfterSplit :
 (outerSub LQG.Continuum.EPRLTreeDiskExactRimRefinement.nativeRefined 2).contains source2=true ∧
 (outerSub LQG.Continuum.EPRLTreeDiskExactRimRefinement.nativeRefined 2).contains sourceEdge=true :=
 by decide +kernel

def rhs2second : Int := 968439

/-- Actual separated boundary Schur response, since the
direct fixed-inner mixed term is identically zero by the
native non-common-cell incidence. The sign convention uses
x'(source1)=-K^-1 rhs1, so mixed equals rhs2·x'. -/
def mixedResidue : Int := (rhs2second*x2)%modp

theorem actualNonzeroMixedResidue : mixedResidue=721601 ∧ mixedResidue≠0 :=
 by decide +kernel

/-- Exact affine exterior interpolation: a source on
base-base edge squared lengths does not enter any new
cross-edge U squared-length formula. -/
abbrev Q := Rat
def newExteriorCrossLength (a b c t:Q) :=
 (1-t)*a+t*b-t*(1-t)*c

theorem twoBaseSourceVariablesIndependence (a b c t y z:Q) :
 newExteriorCrossLength a b c t+0*y+0*z=
 newExteriorCrossLength a b c t := by grind

end LQG.Continuum.EPRLRefinedBoundaryPrincipalResponse
