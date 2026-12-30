import LQG.Canonical.CoherentOppositeBirth
/-! The double-petal contribution does not lie in a closure of the
one-petal truncation just because all magnetic labels are allowed there.
Its center parity annihilates every function of a single old petal,
not just a list of low harmonics. -/
namespace LQG.Canonical.SpecialLoop.Opposite
noncomputable section
open Matrix Finset MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B)
open LQG.Geometry.ALFinite (gauss)
open LQG.Canonical.WedgeDynamics (leg)
def pick (s:Bool)(q:PairG):SU2:=if s then q.2 else q.1
def hidden (s:Bool):PairG:=if s then (Lightlike.SU2.negOne,1) else (1,Lightlike.SU2.negOne)
theorem independent_side (s:Bool)(g:PairG):pick s (hidden s*g)=pick s g:=by
  cases s <;>simp [pick,hidden]
theorem odd_hidden (a b:ℝ)(m:Fin 3)(w:B→ℂ)(p:B)(s:Bool)(g:PairG):
    localWave a b m w p (hidden s*g)= -localWave a b m w p g:=by
  cases s
  · simp [localWave,coherent,before,hidden,neg_arg]
  · exact local_odd _ _ _ _ _ _
/-- No integrability assumption on the test is needed for the vanishing identity. -/
theorem single_orth (a b:ℝ)(m t:Fin 3)(s:Bool)(w:B→ℂ)(p:B)(test:SU2→ℂ):
    (∫g:PairSpace,star (test (pick s (g t)))*localWave a b m w p (g m) ∂commonH)=0:=by
  let c:PairSpace:=Function.update (fun _=>1) m (hidden s)
  have odd (g:PairSpace):star (test (pick s ((c*g) t)))*localWave a b m w p ((c*g) m)=
      -(star (test (pick s (g t)))*localWave a b m w p (g m)):=by
    have fixed:pick s ((c*g) t)=pick s (g t):=by
      by_cases e:t=m
      · subst t;simp [c,Pi.mul_apply,independent_side]
      · simp [c,Pi.mul_apply,Function.update_of_ne e]
    rw [fixed];simp [c,Pi.mul_apply,odd_hidden]
  letI : Measure.IsMulLeftInvariant pairH:=Measure.prod.instIsMulLeftInvariant
  letI : Measure.IsMulLeftInvariant commonH:=Measure.pi.isMulLeftInvariant _
  have e:=integral_mul_left_eq_self (μ:=commonH) (fun g:PairSpace=>star (test (pick s (g t)))*localWave a b m w p (g m)) c
  simp_rw [odd] at e;rw [integral_neg] at e;linear_combination (-1/2:ℂ)*e
theorem joined_orth (a b:ℝ)(t:Fin 3)(s:Bool)(w:B→ℂ)(p:B)(test:SU2→ℂ)(hc:Continuous test):
    (∫g:PairSpace,star (test (pick s (g t)))*joined a b w g p ∂commonH)=0:=by
  have pc:Continuous (pick s):=by cases s; exact continuous_fst; exact continuous_snd
  let f (m:Fin 3) (g:PairSpace):ℂ:=star (test (pick s (g t)))*localWave a b m w p (g m)
  have co (m:Fin 3):Continuous (f m):=((hc.comp (pc.comp (continuous_apply t))).star).mul
    ((local_cont a b m w p).comp (continuous_apply m))
  simp only [joined,Finset.mul_sum]
  rw [integral_finsetSum (f:=f) univ (fun m _=>(co m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_eq_zero (fun m _=>single_orth a b m t s w p test)
#print axioms single_orth
#print axioms joined_orth
end
end LQG.Canonical.SpecialLoop.Opposite
