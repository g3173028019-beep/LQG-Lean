import LQG.Kinematics.RiggedFivePetalWilsonStates
import LQG.Kinematics.OddInsertionForcesSupport
import LQG.Kinematics.CentralSurfacePeriod
/-! The five physically distinguished carrier-point incidences are mandatory
in *every* nonzero Fourier component of the genuine Gauss state, proved
by inserting the central element -I into the actual holonomy word. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Tangents
open PL Set Orbits
open Surface (centre centre_inv centre_comm centre_val)
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
theorem twist_eval (s:ℝ) (i:Fin 5) (g:SU2) (w:Bank) (k:PetalIndex):
    Bipartite.limit _ (twist (flagAt s i 0) g w) (atIndex s k)=
      (if k=(i,false,false) then g else 1)*Bipartite.limit _ w (atIndex s k):=by
  change (if petalFlag s k=petalFlag s (i,false,false) then g else 1)*w _=_
  by_cases e:k=(i,false,false)
  · subst k;simp [Bipartite.limit]
  · rw [if_neg ((all_twenty_distinct s).ne e),if_neg e];rfl
theorem signed_trace (g:SU2):halfCharacter (centre*g)= -halfCharacter g:=by
  change Matrix.trace (centre.val*g.val)= -Matrix.trace g.val
  rw [centre_val,Matrix.neg_mul,Matrix.one_mul,Matrix.trace_neg]
private theorem word_sign (x y z v:SU2):((centre*x)⁻¹*y)*(z⁻¹*v)⁻¹=centre*((x⁻¹*y)*(z⁻¹*v)⁻¹):=by
  rw [mul_inv_rev,centre_inv,←centre_comm x⁻¹];group
theorem ring_sign (s:ℝ) (i j:Fin 5) (w:Bank):
    ringHol s j (Bipartite.limit _ (twist (flagAt s i 0) centre w))=
      (if j=i then centre else 1)*ringHol s j (Bipartite.limit _ w):=by
  let W:=Bipartite.limit (inventory s) (twist (flagAt s i 0) centre w)
  let A:=Bipartite.limit (inventory s) w
  change ((W (atIndex s (j,false,false)))⁻¹*W (atIndex s (j,false,true)))*
    ((W (atIndex s (j,true,false)))⁻¹*W (atIndex s (j,true,true)))⁻¹=
    (if j=i then centre else 1)*((A (atIndex s (j,false,false)))⁻¹*A (atIndex s (j,false,true))*((A (atIndex s (j,true,false)))⁻¹*A (atIndex s (j,true,true)))⁻¹)
  dsimp only [W];simp only [twist_eval]
  by_cases e:j=i
  · subst j;simpa [A] using word_sign (A (atIndex s (i,false,false))) (A (atIndex s (i,false,true))) (A (atIndex s (i,true,false))) (A (atIndex s (i,true,true)))
  · simp [e,A]
theorem five_odd (s:ℝ) (i:Fin 5) (w:Bank):polynomial (twist (flagAt s i 0) centre w) (coeff (witness s))= -polynomial w (coeff (witness s)):=by
  rw [reads,reads];unfold fiveWilson;simp only [ContinuousMap.prod_apply,Word.traced_apply]
  have ly (j:Fin 5):halfCharacter (ringHol s j (Bipartite.limit _ (twist (flagAt s i 0) centre w)))=(if j=i then (-1:ℂ) else 1)*halfCharacter (ringHol s j (Bipartite.limit _ w)):=by
    rw [ring_sign];by_cases e:j=i <;> simp [e,signed_trace]
  simp_rw [ly];rw [Finset.prod_mul_distrib];simp
theorem all_marked {s:ℝ} {m:Orbits.Mode} (hm:m∈(coeff (witness s)).support) (i:Fin 5):flagAt s i 0∈m.support:=
  odd_forces_flag centre (five_odd s i) m hm
#print axioms five_odd
#print axioms all_marked
end LQG.Kinematics.Graph.AnalyticLines.Tangents
