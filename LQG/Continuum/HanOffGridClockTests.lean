import LQG.Continuum.ClockMeasuredFunctional
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
/-! A bounded sequence of *anchor-weighted* true finite spectra is
uniquely determined on continuous tests by all its arithmetic clock
measurements. A moving, rounded relative time is allowed. Exponents
strictly larger than one are essential (escape into UV dust at the
earliest measured clock need not be uniformly continuous from below). -/
noncomputable section
open Filter Finset Polynomial Real
open scoped Topology Polynomial
namespace LQG.Continuum.OffGridClock
open ClockTest SpectralTail
private theorem masspos (L:List ℝ)(P:∀x∈L,0≤x):0≤totalPower 1 L:=by
 induction L with
 | nil=>rfl
 | cons x l ih=>simp only [totalPower,pow_one]
                exact add_nonneg (P _ (by simp)) (ih (fun y hy=>P _ (by simp [hy])))
private theorem single (L:List ℝ)(P:∀x∈L,0≤x)(x:ℝ)(hx:x∈L):x≤totalPower 1 L:=by
 induction L with
 | nil=>simp at hx
 | cons y l ih=>rcases List.mem_cons.mp hx with e|i
                · subst x;simp only [totalPower,pow_one];linarith [masspos l (fun z hz=>P _ (by simp [hz]))]
                · have a:=ih (fun z hz=>P _ (by simp [hz])) i;have b:=P y (by simp)
                  simp only [totalPower,pow_one];linarith
private theorem polynomial_trace (L:List ℝ)(p:ℝ[X]):
 weighted 0 p.eval L=∑i∈p.support,p.coeff i*totalPower (i+1) L:=by
 induction L with
 | nil=>simp [weighted,totalPower]
 | cons x l ih=>
   simp only [weighted,Nat.zero_add,pow_one,ih,totalPower,Polynomial.eval_eq_sum,
     Polynomial.sum_def,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
   congr 1
   exact Finset.sum_congr rfl (fun i hi=>by ring)
private theorem approximates (L:List ℝ)(P:∀x∈L,0≤x)(B δ:ℝ)(dp:0≤δ)
 (cap:totalPower 1 L≤B)(f g:ℝ→ℝ)
 (close:∀x∈Set.Icc (0:ℝ) B,|f x-g x|≤δ):
 dist (weighted 0 f L) (weighted 0 g L)≤δ*B:=by
 obtain ⟨lo,hi⟩:=envelope L 0 f g (-δ) δ P
   (fun x hx=>abs_le.mp (close x ⟨P x hx,(single L P x hx).trans cap⟩))
 rw [Real.dist_eq,abs_le]
 constructor <;> nlinarith only [lo,hi,mul_nonneg dp (sub_nonneg.mpr cap)]

/-- Actual zeroth moment here is the finite ANCHOR trace, not the
number of states. The limit of any continuous test exists as soon as
all the positive integer power traces converge. -/
theorem test_limit (L:ℕ→List ℝ)(P:∀m,∀x∈L m,0≤x)(B:ℝ)(bp:0<B)
 (cap:∀ᶠm in atTop,totalPower 1 (L m)≤B)(z:ℕ→ℝ)
 (mom:∀r,Tendsto (fun m=>totalPower (r+1) (L m)) atTop (𝓝 (z r)))
 (f:ℝ→ℝ)(fc:ContinuousOn f (Set.Icc 0 B)):
 ∃v:ℝ,Tendsto (fun m=>weighted 0 f (L m)) atTop (𝓝 v):=by
 classical
 apply cauchySeq_tendsto_of_complete;apply Metric.cauchySeq_iff.mpr;intro ε ep
 let δ:=ε/(4*B)
 have dp:0<δ:=div_pos ep (by positivity)
 obtain ⟨p,near⟩:=exists_polynomial_near_of_continuousOn 0 B f fc δ dp
 have pl:Tendsto (fun m=>weighted 0 p.eval (L m)) atTop
   (𝓝 (∑i∈p.support,p.coeff i*z i)):=by
   simp_rw [polynomial_trace];exact tendsto_finsetSum _ (fun i _=>(mom i).const_mul _)
 obtain ⟨N,np⟩:=Metric.cauchySeq_iff.mp pl.cauchySeq (ε/2) (half_pos ep)
 obtain ⟨K,kb⟩:=eventually_atTop.mp cap
 have err(m)(hm:K≤m): dist (weighted 0 f (L m)) (weighted 0 p.eval (L m))≤δ*B:=
   approximates _ (P m) B δ dp.le (kb m hm) _ _ (fun x hx=>by simpa only [abs_sub_comm] using (near x hx).le)
 have DB:δ*B=ε/4:=by dsimp [δ];field_simp;ring
 refine ⟨max K N,?_⟩;intro m hm n hn
 calc
  _ ≤ dist (weighted 0 f (L m)) (weighted 0 p.eval (L m))+
        dist (weighted 0 p.eval (L m)) (weighted 0 f (L n)):=dist_triangle .. 
  _ ≤ dist (weighted 0 f (L m)) (weighted 0 p.eval (L m))+
        (dist (weighted 0 p.eval (L m)) (weighted 0 p.eval (L n))+
         dist (weighted 0 p.eval (L n)) (weighted 0 f (L n))):=by gcongr;apply dist_triangle
  _ < ε:=by
    have h1:=err m ((le_max_left ..).trans hm)
    have h2:=err n ((le_max_left ..).trans hn)
    have h3:=np m ((le_max_right ..).trans hm) n ((le_max_right ..).trans hn)
    rw [dist_comm (weighted 0 p.eval (L n)) (weighted 0 f (L n))]
    linarith

private theorem uniform_exponent (B q:ℝ)(qp:0<q)(r:ℕ→ℝ)(conv:Tendsto r atTop (𝓝 q))
 (ε:ℝ)(ep:0<ε):∀ᶠm in atTop,∀x∈Set.Icc (0:ℝ) B,|x^(r m)-x^q|<ε:=by
 let S: Set (ℝ×ℝ):=(Set.Icc 0 B) ×ˢ (Set.Icc (q/2) (q+1))
 let F:=fun y:ℝ×ℝ=>y.1^y.2
 have cont:ContinuousOn F S:=by
   intro w hw
   exact (Real.continuousAt_rpow_of_pos w (lt_of_lt_of_le (half_pos qp) hw.2.1)).continuousWithinAt
 have unif:UniformContinuousOn F S:=(isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cont
 obtain ⟨δ,dp,sm⟩:=Metric.uniformContinuousOn_iff.mp unif ε ep
 have nb:=conv.eventually (Metric.ball_mem_nhds q dp)
 filter_upwards [nb,conv.eventually_gt_const (show q/2<q by linarith),
   conv.eventually_lt_const (show q<q+1 by linarith)] with m hm lo hi
 intro x hx
 have close:dist (x,r m) (x,q)<δ:=by simpa [Prod.dist_eq] using hm
 have a:=sm (x,r m) ⟨hx,lo.le,hi.le⟩ (x,q) ⟨hx,by linarith,by linarith⟩ close
 simpa only [F,Real.dist_eq] using a

/-- No subsequence can yield a different limit because of how its
physical clock was rounded. The SAME v applies to every q_m→q>0,
even if the individual regulator spectra have no pointwise limit. -/
theorem rounded_tests (L:ℕ→List ℝ)(P:∀m,∀x∈L m,0≤x)(B:ℝ)(bp:0<B)
 (cap:∀ᶠm in atTop,totalPower 1 (L m)≤B)(z:ℕ→ℝ)
 (mom:∀r,Tendsto (fun m=>totalPower (r+1) (L m)) atTop (𝓝 (z r)))
 (q:ℝ)(qp:0<q):∃v:ℝ,∀r:ℕ→ℝ,Tendsto r atTop (𝓝 q)→
 Tendsto (fun m=>weighted 0 (fun x=>x^(r m)) (L m)) atTop (𝓝 v):=by
 obtain ⟨v,V⟩:=test_limit L P B bp cap z mom (fun x=>x^q)
   (Real.continuous_rpow_const qp.le).continuousOn
 refine ⟨v,?_⟩;intro r conv
 apply Metric.tendsto_atTop.mpr;intro ε ep
 let δ:=ε/(3*B)
 have dp:0<δ:=div_pos ep (by positivity)
 have a:=uniform_exponent B q qp r conv δ dp
 obtain ⟨N,good⟩:=eventually_atTop.mp (a.and cap)
 obtain ⟨K,near⟩:=Metric.tendsto_atTop.mp V (ε/2) (half_pos ep)
 refine ⟨max N K,?_⟩;intro m hm
 obtain ⟨close,capm⟩:=good m ((le_max_left ..).trans hm)
 have err:=approximates (L m) (P m) B δ dp.le capm _ _ (fun x hx=>(close x hx).le)
 have nb:=near m ((le_max_right ..).trans hm)
 have DB:δ*B=ε/3:=by dsimp [δ];field_simp;ring
 exact lt_of_le_of_lt (dist_triangle _ (weighted 0 (fun x=>x^q) (L m)) _) (by linarith)
#print axioms test_limit
#print axioms rounded_tests
end LQG.Continuum.OffGridClock
