import LQG.Canonical.UntouchedGrasp
import LQG.Canonical.ChildConstraintMatrix
import LQG.Canonical.CoherentOppositeBirth
/-! Decode a general normalized six-germ magnetic coefficient into its
actual Haar-orthogonal traceless fundamental loop modes in the original
wedge chart. This is needed to compare *two different graph cutoffs*;
it is not postulated only on the first-column image. -/
namespace LQG.Canonical.ChildOpen.TwoLoop
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Canonical.SpecialLoop LQG.Canonical.HalfArray
open LQG.Geometry.HalfSpinActual (B)
def element (v:Index 6→ℂ) (q:B)(z:IX):ℂ:=∑b:Fin 2,eps z.1 b*v (Untouched.sixOld q (z.2,b))
theorem close_synth (v:Index 6→ℂ) (q:B) (g:SU2):
    Untouched.close v g q=synth (element v q) ent g:=by
  simp only [Untouched.close,Untouched.takeOld,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    synth,Fintype.sum_prod_type,element,Finset.sum_mul,ent]
  apply sum_congr rfl;intro k _;apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
def raw (k:Fin 3)(v:Index 6→ℂ)(q:B):ℂ:=(∑z:IX,star (SpecialLoop.weights k z)*element v q z)/2
theorem raw_haar (k:Fin 3)(v:Index 6→ℂ)(q:B):
    (∫g:SU2,star (hloop k g)*Untouched.close v g q ∂H)=raw k v q:=by
  simp_rw [close_synth];rw [hloop,gram_delta _ _ _ cnt (1/2) second]
  unfold raw;rw [sum_div];apply sum_congr rfl;intro z _;ring
theorem phase_read (f:Fin 3→ℂ)(k:Fin 3):
    (∫g:SU2,star (hloop k g)*synth f hloop g ∂H)=f k:=by
  let delta:Fin 3→ℂ:=fun j=>if j=k then 1 else 0
  have repr (g:SU2):synth delta hloop g=hloop k g:=by simp [synth,delta,ite_mul]
  simp_rw [←repr] at ⊢
  rw [gram_delta _ _ _ loop_cont 1 loop_gram];simp [dotProduct,delta,ite_mul]
def decode (d:Fin 6)(k:Fin 3)(v:Rows→ℂ)(q:B):ℂ:=
  (Real.sqrt 2:ℂ)*raw k (fun z=>v (d,z)) (q ∘ (route d).symm)
theorem raw_smul (k:Fin 3)(v:Index 6→ℂ)(q:B)(c:ℂ):
    raw k (c •v) q=c*raw k v q:=by
  simp only [raw,element,Pi.smul_apply,smul_eq_mul]
  rw [←mul_div_assoc,mul_sum];congr 1;apply sum_congr rfl;intro z _
  simp only [mul_sum];apply sum_congr rfl;intro b _;ring
theorem decode_born (d:Fin 6)(k:Fin 3)(a:ℝ)(w:B→ℂ)(q:B):
    decode d k (bornVec a w) q=(2*(a:ℂ))*(hands (wi d) (wj d) k*ᵥw) q:=by
  let s:=(q ∘ (route d).symm)
  have close (g:SU2):Untouched.close (lift (perm (route d) w)) g s=grow (wi d) (wj d) w g q:=by
    rw [Untouched.close_first,←routed_grow]
    change grow (wi d) (wj d) w g (s ∘ route d)=_
    congr 1;funext i;simp [s,Function.comp]
  have harm:raw k (lift (perm (route d) w)) s=(hands (wi d) (wj d) k*ᵥw) q:=by
    rw [←raw_haar];simp_rw [close];exact phase_read _ k
  change (Real.sqrt 2:ℂ)*raw k (((Real.sqrt 2*a:ℝ):ℂ) •lift (perm (route d) w)) s=_
  rw [raw_smul,harm];have rt:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  have rt':(Real.sqrt 2:ℂ)^2=2:=by exact_mod_cast rt
  simp only [Complex.ofReal_mul];linear_combination (a:ℂ)*((hands (wi d) (wj d) k*ᵥw) q)*rt'
#print axioms raw_haar
#print axioms decode_born
end
end LQG.Canonical.ChildOpen.TwoLoop
