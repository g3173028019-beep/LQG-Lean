import LQG.SpinFoam.MagneticBasisTransport
import LQG.SpinFoam.TwoEndOrbitalAverage

/-! Two genuine independent SU₂ boundary polarizations sample an arbitrary
magnetic propagator. The normalized coherent L² norm equals its full
Hilbert–Schmidt square divided by (2j+1)², including off-diagonal components. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin
open Complex MeasureTheory Matrix Finset Edge
open scoped ComplexConjugate
noncomputable section

abbrev pairIx(n:ℕ):=MagIx n × MagIx n
def probePair (n:ℕ)(i:pairIx n)(g:rotations):ℂ:=D n g.1 i.1 0 * conj (D n g.2 i.2 0)
def packet (n:ℕ)(a:pairIx n→ℂ)(g:rotations):ℂ:=∑i,a i*probePair n i g

theorem probe_cont (n:ℕ)(i:pairIx n):Continuous (probePair n i):=
  (((Dc n).matrix_elem _ _).comp continuous_fst).mul (continuous_conj.comp (((Dc n).matrix_elem _ _).comp continuous_snd))

theorem probe_orthogonal (n:ℕ)(i j:pairIx n):
    (∫g:rotations,probePair n i g*conj (probePair n j g) ∂rotationMeasure)=
      if i=j then (((n:ℂ)+1)⁻¹)^2 else 0:=by
  have e(g:rotations):probePair n i g*conj (probePair n j g)=
      (D n g.1 i.1 0 * conj (D n g.1 j.1 0))*(D n g.2 j.2 0 * conj (D n g.2 i.2 0)):=by simp [probePair];ring
  simp_rw [e]
  rw [integral_prod_mul (fun u=>D n u i.1 0*conj (D n u j.1 0)) (fun v=>D n v j.2 0*conj (D n v i.2 0))]
  change moment i.1 (0:MagIx n) j.1 0*moment j.2 (0:MagIx n) i.2 0=_
  rw [schur_same,schur_same]
  by_cases X:i.1=j.1 <;> by_cases Y:i.2=j.2 <;> simp [X,Y,Prod.ext_iff,eq_comm,sq]

theorem packet_cross (n:ℕ)(a b:pairIx n→ℂ):
  (∫g:rotations,packet n a g*conj (packet n b g) ∂rotationMeasure)=
       (((n:ℂ)+1)⁻¹)^2 * ∑i,a i*conj (b i):=by
  let f(i j:pairIx n)(g:rotations):= (a i*conj (b j))*(probePair n i g*conj (probePair n j g))
  have fc(i j:pairIx n):Continuous (f i j):=continuous_const.mul ((probe_cont n i).mul (continuous_conj.comp (probe_cont n j)))
  have eq(g:rotations):packet n a g*conj (packet n b g)=∑i,∑j,f i j g:=by
    simp only [packet,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;unfold f;ring
  have ei(i j:pairIx n):Integrable (f i j) rotationMeasure:=(fc i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [eq]
  rw [integral_finsetSum univ (fun i _=>integrable_finsetSum univ (fun j _=>ei i j))]
  simp_rw [integral_finsetSum univ (fun j _=>ei _ j)]
  simp only [f,integral_const_mul,probe_orthogonal,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,Finset.mul_sum]
  exact sum_congr rfl fun i _=>mul_comm _ _

theorem packet_hs (n:ℕ)(a:pairIx n→ℂ):
  ((n:ℝ)+1)^2*(∫g:rotations,‖packet n a g‖^2 ∂rotationMeasure)=∑i,‖a i‖^2:=by
  have H:=packet_cross n a a
  simp only [Complex.mul_conj',←ofReal_pow,integral_complex_ofReal,←ofReal_sum] at H
  apply Complex.ofReal_injective
  simp only [ofReal_mul,ofReal_pow,ofReal_add,ofReal_natCast,ofReal_one]
  rw [H,←mul_assoc,←mul_pow,mul_inv_cancel₀ (by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)),one_pow,one_mul]
#print axioms probe_orthogonal
#print axioms packet_hs
end
end LQG.SpinFoam.Magnetic
