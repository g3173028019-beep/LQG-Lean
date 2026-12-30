import LQG.Canonical.OppositeTwoLoopHaar
import LQG.Canonical.SpecialLoopProduct
/-! A single AALM refinement with all six tetrahedral special petals.
Group its SU(2) coordinates into the three opposite-edge pairs. This
is a reindexing of actual independent graph holonomies, not an added
orthogonality assumption on paths in a history tree. -/
namespace LQG.Canonical.SpecialLoop.Opposite
noncomputable section
open Finset Matrix MeasureTheory LQG.Kinematics.Graph
open LQG.Geometry.HalfSpinActual (B)
open LQG.Canonical.WedgeDynamics
def addr (m:Fin 3) (side:Bool):Fin 6:=if side then ⟨5-m.val,by omega⟩ else ⟨m.val,by omega⟩
theorem address_bijection:Function.Bijective (fun q:Fin 3×Bool=>addr q.1 q.2):=by decide
theorem actual_wedges (m:Fin 3):
    (wi (addr m false),wj (addr m false))=(0,jn m) ∧
    (wi (addr m true),wj (addr m true))=(kn m,ln m):=by fin_cases m <;>decide
abbrev PairG:=SU2×SU2
abbrev PairSpace:=Fin 3→PairG
abbrev pairH:Measure PairG:=H.prod H
abbrev commonH:Measure PairSpace:=Measure.pi fun _=>pairH
def localWave (a b:ℝ) (m:Fin 3) (w:B→ℂ) (p:B) (z:PairG):ℂ:=both a b m w z.1 z.2 p
theorem joint_cont (i j k l:Fin 4) (w:B→ℂ) (p:B):
    Continuous (fun z:PairG=>before i j k l w z.1 z.2 p):=by
  have inner (q:B):Continuous (fun z:PairG=>grow i j w z.1 q):=
    (synth_cont (fun u=>(hands i j u*ᵥw) q) hloop loop_cont).comp continuous_fst
  have coeff (u:Fin 3):Continuous (fun z:PairG=>(hands k l u*ᵥgrow i j w z.1) p):=by
    change Continuous (fun z:PairG=>∑q:B,hands k l u p q * grow i j w z.1 q)
    exact continuous_finsetSum _ (fun q _=>continuous_const.mul (inner q))
  change Continuous (fun z:PairG=>∑u:Fin 3,(hands k l u*ᵥgrow i j w z.1) p*hloop u z.2)
  exact continuous_finsetSum _ (fun u _=>(coeff u).mul ((loop_cont u).comp continuous_snd))
theorem local_cont (a b:ℝ)(m:Fin 3)(w:B→ℂ)(p:B):Continuous (localWave a b m w p):=by
  have eq:localWave a b m w p=fun z:PairG=>((8*a*b:ℝ):ℂ)*before 0 (jn m) (kn m) (ln m) w z.1 z.2 p:=
    funext (fun z=>coherent a b m w _ _ p)
  rw [eq]
  have C:Continuous (fun _:PairG=>((8*a*b:ℝ):ℂ)):=continuous_const
  exact C.mul (joint_cont 0 (jn m) (kn m) (ln m) w p)
theorem neg_arg (i j:Fin 4)(w:B→ℂ)(g:SU2):grow i j w (Lightlike.SU2.negOne*g)= -grow i j w g:=by
  funext p;simp [grow,synth,center_odd]
theorem neg_input (i j:Fin 4)(w:B→ℂ)(g:SU2):grow i j (-w) g= -grow i j w g:=by
  funext p;simp [grow,synth,Matrix.mulVec_neg]
theorem local_odd (a b:ℝ)(m:Fin 3)(w:B→ℂ)(p:B)(z:PairG):
    localWave a b m w p ((Lightlike.SU2.negOne,1)*z)= -localWave a b m w p z:=by
  simp [localWave,coherent,before,neg_arg,neg_input]
theorem off_diag (a b:ℝ)(m t:Fin 3)(hmt:m≠t)(v w:B→ℂ)(p:B):
    (∫g:PairSpace,star (localWave a b m v p (g m))*localWave a b t w p (g t) ∂commonH)=0:=by
  let c:PairSpace:=Function.update (fun _=>1) m (Lightlike.SU2.negOne,1)
  have odd (g:PairSpace):star (localWave a b m v p ((c*g) m))*localWave a b t w p ((c*g) t)=
      -(star (localWave a b m v p (g m))*localWave a b t w p (g t)):=by
    simp [c,Pi.mul_apply,Function.update_of_ne hmt.symm,local_odd]
  letI : Measure.IsMulLeftInvariant pairH:=Measure.prod.instIsMulLeftInvariant
  letI : Measure.IsMulLeftInvariant commonH:=Measure.pi.isMulLeftInvariant _
  have e:=integral_mul_left_eq_self (μ:=commonH)
    (fun g:PairSpace=>star (localWave a b m v p (g m))*localWave a b t w p (g t)) c
  simp_rw [odd] at e;rw [integral_neg] at e;linear_combination (-1/2:ℂ)*e
#print axioms actual_wedges
#print axioms joint_cont
#print axioms off_diag
end
end LQG.Canonical.SpecialLoop.Opposite
