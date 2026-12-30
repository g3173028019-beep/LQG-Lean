import LQG.Canonical.PhaseTorus
/-! Strong Schrödinger evolution for an arbitrary real dispersion on
complete pure-point spectral blocks. Arbitrarily late returns follow
for every normalizable packet, not just finite spectral superpositions
or rationally commensurate frequencies. -/
namespace LQG.Canonical.PhaseTorus
noncomputable section
open Filter Topology
variable {ι:Type*} {E:ι→Type*} [∀i,NormedAddCommGroup (E i)] [∀i,NormedSpace ℂ (E i)]
def phase(ω:ι→ℝ)(t:ℝ)(i:ι):Circle:=Circle.exp (-(t*ω i))
@[simp] theorem phase_zero(ω:ι→ℝ):phase ω 0=1:=by funext i;simp [phase]
theorem phase_add(ω:ι→ℝ)(t s:ℝ):phase ω (t+s)=phase ω t*phase ω s:=by
  funext i;change Circle.exp (-((t+s)*ω i))=Circle.exp (-(t*ω i))*Circle.exp (-(s*ω i))
  rw [show -((t+s)*ω i)=(-(t*ω i))+(-(s*ω i)) by ring,Circle.exp_add]
theorem phase_cont(ω:ι→ℝ):Continuous (phase ω):=continuous_pi fun i=>by unfold phase;fun_prop
def evolve(ω:ι→ℝ)(t:ℝ)(x:lp E 2):lp E 2:=turn (phase ω t) x
@[simp] theorem evolve_zero(ω:ι→ℝ)(x:lp E 2):evolve ω 0 x=x:=by rw [evolve,phase_zero,turn_one]
theorem evolve_add(ω:ι→ℝ)(t s:ℝ)(x:lp E 2):evolve ω (t+s) x=evolve ω t (evolve ω s x):=by
  rw [evolve,phase_add,turn_mul];rfl
theorem evolves_continuously(ω:ι→ℝ)(x:lp E 2):Continuous (fun t=>evolve ω t x):=
  (continuous_packet x).comp (phase_cont ω)
theorem return_dist(ω:ι→ℝ)(τ:ℝ)(x:lp E 2){i j:ℕ}(h:i≤j):
    dist (evolve ω ((j-i:ℕ)*τ) x) x=dist (evolve ω ((j:ℝ)*τ) x) (evolve ω ((i:ℝ)*τ) x):=by
  calc
    _=dist (turn (phase ω (i*τ)) (evolve ω ((j-i:ℕ)*τ) x)) (turn (phase ω (i*τ)) x):=(dist_turn ..).symm
    _=_:=by
      change dist (evolve ω (i*τ) (evolve ω ((j-i:ℕ)*τ) x)) _=_
      rw [←evolve_add,Nat.cast_sub h];ring_nf;rfl
theorem recurrent(ω:ι→ℝ)(τ:ℝ)(x:lp E 2){ε:ℝ}(hε:0<ε)(M:ℕ):
    ∃n:ℕ,M≤n ∧ dist (evolve ω (n*τ) x) x<ε:=by
  let a(n:ℕ):lp E 2:=evolve ω (n*τ) x
  obtain ⟨_,_,s,hs,hc⟩:=(compact_packet x).tendsto_subseq (x:=a) (fun n=>⟨_,rfl⟩)
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hc.cauchySeq ε hε
  have g(k:ℕ):s N+k≤s (N+k):=by
    induction k with
    | zero => simp
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hs (Nat.lt_succ_self _)))
  have h:s N≤s (N+M):=hs.monotone (Nat.le_add_right _ _)
  refine ⟨s (N+M)-s N,by have := g M;omega,?_⟩
  rw [return_dist ω τ x h]
  exact hN (N+M) (Nat.le_add_right _ _) N le_rfl
#print axioms evolves_continuously
#print axioms recurrent
end
end LQG.Canonical.PhaseTorus
