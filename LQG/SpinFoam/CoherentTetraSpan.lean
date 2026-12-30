import LQG.SpinFoam.PhysicalMagneticVertex
import LQG.SpinFoam.BivalentSinglet

/-! Exact span of four-leg overlap polynomials. Allows projection on an
invariant sector by performing one compact group integral of products of
kernels rather than treating their coherent labels as independent. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Finset Edge
open scoped ComplexConjugate
noncomputable section

def tetraOverlap (s:Spins)(u v:Directions):ℂ:=∏i,herm (ray (u i)) (ray (v i))^(s i)

theorem tetra_overlap_expands (s:Spins)(u v:Directions):tetraOverlap s u v=
    ∑q:Ix s,conj (coherentBasis s u q)*coherentBasis s v q:=by
  unfold tetraOverlap
  simp_rw [magnetic_overlap]
  rw [Fintype.prod_sum]
  apply sum_congr rfl;intro p _
  rw [coherentBasis,coherentBasis,map_prod,prod_mul_distrib]

theorem probe_synthesis (s:Spins)(q:Ix s):
  ∃b:Directions→₀ℂ,∀v,coherentBasis s v q=
     ∑u∈b.support,conj (b u)*tetraOverlap s u v:=by
  classical
  obtain ⟨b,hb⟩:=finite_probes s q
  refine ⟨b,fun v=>?_⟩
  simp_rw [tetra_overlap_expands,mul_sum,←mul_assoc]
  rw [sum_comm]
  have transfer (p:Ix s):(∑u∈b.support,conj (b u)*conj (coherentBasis s u p)*coherentBasis s v p)=
      (if p=q then 1 else 0)*coherentBasis s v p:=by
    rw [←sum_mul];congr 1
    have e:=congrArg (fun z:ℂ=>conj z) (hb p)
    simpa [map_mul,unitMag] using e
  simp_rw [transfer];simp [ite_mul]

theorem magnetic_overlap_expansion (s:Spins){F:Directions→ℂ}(M:hasMagnetic s F):
  ∃(a:Ix s→ℂ)(b:Ix s→Directions→₀ℂ),∀v,F v=
     ∑q:Ix s, ∑u∈(b q).support, (a q*conj (b q u))*tetraOverlap s u v:=by
  obtain ⟨a,ha⟩:=M
  choose b h using probe_synthesis s
  refine ⟨a,b,fun v=>?_⟩
  rw [ha];apply sum_congr rfl;intro q _
  rw [h q v,mul_sum];apply sum_congr rfl;intro u _;ring

#print axioms magnetic_overlap_expansion
end
end LQG.SpinFoam.Magnetic
