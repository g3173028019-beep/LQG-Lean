import LQG.Canonical.FormModes
import LQG.Canonical.PhaseRecurrence
/-! Scalar-clock unitary group on the original Hilbert space. The
dispersion is supplied explicitly by the physical square-root prescription.
Every spectral block has its actual phase; all normalizable initial states
have a compact orbit closure and arbitrarily late norm returns. -/
namespace LQG.Canonical.FormOperator
noncomputable section
open PhaseTorus
variable {D H:Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def clock(d:Data D H)(ω:ℂ→ℝ)(t:ℝ)(x:H):H:=(modes d).symm (evolve ω t (modes d x))
theorem clock_zero(d:Data D H)(ω:ℂ→ℝ)(x:H):clock d ω 0 x=x:=by simp [clock]
theorem clock_add(d:Data D H)(ω:ℂ→ℝ)(s t:ℝ)(x:H):
    clock d ω (s+t) x=clock d ω s (clock d ω t x):=by simp [clock,evolve_add]
theorem clock_dist(d:Data D H)(ω:ℂ→ℝ)(t:ℝ)(x y:H):
    dist (clock d ω t x) (clock d ω t y)=dist x y:=by
  rw [clock,clock,(modes d).symm.dist_map,PhaseTorus.evolve,PhaseTorus.evolve,dist_turn,(modes d).dist_map]
theorem clock_cont(d:Data D H)(ω:ℂ→ℝ)(x:H):Continuous (fun t=>clock d ω t x):=
  (modes d).symm.continuous.comp (evolves_continuously ω (modes d x))
theorem clock_eigen(d:Data D H)(ω:ℂ→ℝ)(t:ℝ){μ:ℂ}(v:block d μ):
    clock d ω t (v:H)=(phase ω t μ:ℂ) •(v:H):=by
  change (modes d).symm _=_
  rw [←modes_single d v,LinearIsometryEquiv.apply_symm_apply,←map_smul]
  apply congrArg (modes d).symm
  apply lp.ext;funext i
  by_cases h:i=μ
  · subst i;rfl
  · change (phase ω t i:ℂ) •(lp.single (E:=fun ν=>block d ν) 2 μ v i)=(phase ω t μ:ℂ) •(lp.single (E:=fun ν=>block d ν) 2 μ v i)
    rw [lp.single_apply_ne _ _ _ h,smul_zero,smul_zero]
theorem clock_compact(d:Data D H)(ω:ℂ→ℝ)(x:H):
    ∃C:Set H,IsCompact C ∧ ∀t,clock d ω t x∈C:=by
  exact ⟨(modes d).symm '' Set.range (fun θ=>turn θ (modes d x)),
    (compact_packet _).image (modes d).symm.continuous,fun t=>⟨_,⟨phase ω t,rfl⟩,rfl⟩⟩
theorem clock_recurrent(d:Data D H)(ω:ℂ→ℝ)(τ:ℝ)(x:H){ε:ℝ}(hε:0<ε)(M:ℕ):
    ∃n:ℕ,M≤n ∧ dist (clock d ω (n*τ) x) x<ε:=by
  obtain ⟨n,hn,h⟩:=recurrent ω τ (modes d x) hε M
  refine ⟨n,hn,?_⟩
  calc
    dist (clock d ω (n*τ) x) x=dist (modes d (clock d ω (n*τ) x)) (modes d x):=((modes d).dist_map ..).symm
    _<ε:=by simpa only [clock,LinearIsometryEquiv.apply_symm_apply] using h
#print axioms clock_eigen
#print axioms clock_recurrent
end
end LQG.Canonical.FormOperator
