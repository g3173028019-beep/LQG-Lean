import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonStableExcitedZeroBranches

/-! Actual stable leading spectrum: lowest-frequency balanced
occupations, simple regular zero roots and critical accumulation
coefficient arithmetic. Source spectral assertions are analytical. -/

section Field
variable {R : Type} [Field R]

theorem stable_frequency_endpoint
    (w wi xc xi eps Omega : R)
    (hw:w*wi=1) (hc:2*xc=w^2) (he:xi=xc-eps)
    (ho:Omega^2=w^2-4*xi^2*wi^2)
    (h2:(2:R)≠0) :
    Omega^2=4*eps-4*eps^2*wi^2 := by grind

theorem pair_excitation_root
    (e N Omega : R) (h:e+2*N*Omega=0) :
    2*N*Omega= -e := by grind

theorem critical_jacobian_coefficient
    (N ni c ci Omega fp : R)
    (hn:N*ni=1) (hc:c*ci=1)
    (h1:2*N*Omega=c)
    (h2:Omega*fp= -4*N) :
    fp= -8*N^2*ci := by grind

theorem critical_separation_coefficient
    (eps Omega N c : R)
    (he:4*eps=Omega^2)
    (h:2*N*Omega=c) :
    16*N^2*eps=c^2 := by grind

theorem three_axis_count_coefficient (N d : R)
    (h:2*d=(N+1)*(N+2)) :
    2*d=N^2+3*N+2 := by grind

theorem branch_span (e w N : R) :
    e+2*N*w=2*N*w+e := by grind

end Field

#print axioms stable_frequency_endpoint
#print axioms critical_jacobian_coefficient
#print axioms critical_separation_coefficient
end LQG.Phenomenology.HybridInflatonStableExcitedZeroBranches
