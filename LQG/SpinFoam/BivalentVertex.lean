import LQG.SpinFoam.CoherentTetraSpan

/-! In the unbounded three-internal-triangle bubble with zero external
spins, every shared tetrahedron has two equal nonzero legs. After the
physical four noncompact integrations, its exact dependence on the two
incident coherent directions is the invariant bracket to the power 2j.
No statement about the remaining spin-dependent dynamical coefficient. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Edge Complex Finset MeasureTheory
open scoped ComplexConjugate Matrix
noncomputable section

def bivalentSpins (n:ℕ):Spins:=![n,n,0,0]
def bracket (u:Directions):ℂ:=areaDet (ray (u 0)) (ray (u 1))
def turn (g:SU2)(v:Directions):Directions:=fun i=>g*v i

theorem rotate_pair (n:ℕ)(u v:Directions):
 ((n:ℂ)+1)*(∫g:SU2,tetraOverlap (bivalentSpins n) u (turn g v) ∂H)=conj (bracket u)^n*bracket v^n:=by
  have d0:bivalentSpins n 0=n:=rfl
  have d1:bivalentSpins n 1=n:=rfl
  have d2:bivalentSpins n 2=0:=rfl
  have d3:bivalentSpins n 3=0:=rfl
  simp only [tetraOverlap,Fin.prod_univ_four,d0,d1,d2,d3,turn,ray_mul,pow_zero,mul_one,bracket]
  simpa only [mul_pow] using paired_singlet n (ray_unit (u 0)) (ray_unit (u 1)) (ray_unit (v 0)) (ray_unit (v 1))

theorem bivalent_factorization {F:Directions→ℂ}{n:ℕ}(M:hasMagnetic (bivalentSpins n) F)
    (inv:∀g v,F (turn g v)=F v):
  ∃C:ℂ,∀v,F v=C*bracket v^n:=by
  obtain ⟨a,b,E⟩:=magnetic_overlap_expansion _ M
  let s:=bivalentSpins n
  let mix(q:Ix s)(u:Directions):ℂ:=a q*conj (b q u)
  let C:ℂ:=∑q:Ix s,∑u∈(b q).support, mix q u*conj (bracket u)^n
  have den:(n:ℂ)+1≠0:=by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨C/((n:ℂ)+1),fun v=>?_⟩
  have ctr(u:Directions): Continuous (fun g:SU2=>tetraOverlap s u (turn g v)):=by
    unfold tetraOverlap turn
    apply continuous_finsetProd;intro i _
    have rh:Continuous (fun g:SU2=>ray (g*v i)):=ray_cont.comp (continuous_id.mul continuous_const)
    unfold herm;fun_prop
  have I (q:Ix s)(u:Directions):Integrable (fun g:SU2=>mix q u*tetraOverlap s u (turn g v)) H:=
    (continuous_const.mul (ctr u)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have avg:F v=∫g:SU2,F (turn g v) ∂H:=by simp_rw [inv];simp
  rw [avg]
  simp_rw [E (turn _ v)]
  change (∫g:SU2,∑q:Ix s,∑u∈(b q).support,mix q u*tetraOverlap s u (turn g v) ∂H)=_
  rw [integral_finsetSum _ (fun q _=>integrable_finsetSum _ (fun u _=>I q u))]
  simp_rw [integral_finsetSum _ (fun u _=>I _ u),integral_const_mul]
  have avgU (u:Directions): (∫g:SU2,tetraOverlap s u (turn g v) ∂H)=(conj (bracket u)^n*bracket v^n)/((n:ℂ)+1):=by
    apply (eq_div_iff den).2;simpa [mul_comm,s] using rotate_pair n u v
  simp_rw [avgU]
  simp only [C,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl;intro q _;apply sum_congr rfl;intro u _;ring

theorem physical_bivalent_vertex (γ:ℝ)(D:Boundary)(cross n:ℕ)(two:localSpins D=bivalentSpins n):
  ∃C:ℂ,∀v,jointValue γ D cross v=C*bracket v^n:=by
  apply bivalent_factorization (F:=jointValue γ D cross) (n:=n)
  · rw [←two];exact vertex_magnetic γ D cross
  · exact joint_rotation γ D cross

theorem coincident_vertex_zero (γ:ℝ)(D:Boundary)(cross n:ℕ)(hn:0<n)(two:localSpins D=bivalentSpins n)(v:Directions)(parallel:bracket v=0):
    jointValue γ D cross v=0:=by
  obtain ⟨C,E⟩:=physical_bivalent_vertex γ D cross n two
  rw [E v,parallel,zero_pow hn.ne',mul_zero]

#print axioms physical_bivalent_vertex
#print axioms coincident_vertex_zero
end
end LQG.SpinFoam.Magnetic
