import LQG.Canonical.SingleLoopMaximal
/-! For the physical j≥1/2 part of (37), the maximal Jacobi operator
is actually self-adjoint. The adjoint of the finite-character
restriction is this maximal domain; no boundary condition can be
imposed at infinite spin. The graph-changing two-valent operator of
Zhang--Lewandowski--Ma 1805.08644 has different coefficients. -/
namespace LQG.Canonical.SingleLoop.Maximal
noncomputable section
open Filter Topology Finset
open scoped InnerProductSpace LinearPMap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b:HilbertBasis ℕ ℂ H)
theorem parseval_pair (x y:H):
    HasSum (fun n=>star (co b x n)*co b y n) (inner ℂ x y):=by
  simpa only [co,Complex.star_def,inner_conj_symm] using b.hasSum_inner_mul_inner x y
theorem formal:(op b).IsFormalAdjoint (op b):=by
  intro x y
  have h:HasSum (fun n=>star (co b (x:H) n)*jac hop (co b (y:H)) n-
      star (jac hop (co b (x:H)) n)*co b (y:H) n)
      (inner ℂ (x:H) (op b y)-inner ℂ (op b x) (y:H)):=by
    simpa only [←coefficients b x _,←coefficients b y _] using
      (parseval_pair b (x:H) (op b y)).sub (parseval_pair b (op b x) (y:H))
  have lim:=h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hflux:Tendsto (flux hop (co b (x:H)) (co b (y:H))) atTop (𝓝 (inner ℂ (x:H) (op b y)-inner ℂ (op b x) (y:H))):=by
    apply lim.congr
    intro n;exact green hop _ _ n
  have e:=flux_limit_zero (x:=co b (x:H)) (y:=co b (y:H))
      (b.hasSum_norm_inner_sq (x:H)).summable (b.hasSum_norm_inner_sq (y:H)).summable hflux
  exact (sub_eq_zero.mp e).symm
theorem adjoint_from_modes (T:H→ₗ.[ℂ] H) (hd:Dense (T.domain:Set H))
    (mem:∀n,b n∈T.domain) (mode:∀n,T ⟨b n,mem n⟩=onMode b n):T.adjoint≤op b:=by
  have h(x:T.adjoint.domain):Matches b x (T.adjoint x):=by
    intro i
    have t:=LinearPMap.adjoint_isFormalAdjoint hd x ⟨b i,mem i⟩
    rw [mode] at t
    simpa only [co,inner_conj_symm,inner_onMode] using congrArg (starRingEnd ℂ) t
  refine ⟨fun x hx=>⟨_,h ⟨x,hx⟩⟩,?_⟩
  intro x y eq
  apply unique b (h x)
  rw [eq];exact coefficients b y
theorem selfAdjoint:IsSelfAdjoint (op b):=by
  rw [LinearPMap.isSelfAdjoint_def]
  exact le_antisymm (adjoint_from_modes b _ (dense_domain b) (mode_mem b) (mode_eval b))
    ((formal b).le_adjoint (dense_domain b))
def finitePart:H→ₗ.[ℂ] H:=(op b).domRestrict (Submodule.span ℂ (Set.range b))
theorem finite_domain:(finitePart b).domain=Submodule.span ℂ (Set.range b):=inf_eq_left.mpr (span_le b)
theorem finite_adjoint:(finitePart b).adjoint=op b:=by
  have hd:Dense ((finitePart b).domain:Set H):=by
    rw [finite_domain];exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  have hm(n:ℕ):b n∈(finitePart b).domain:=by rw [finite_domain];exact Submodule.subset_span ⟨n,rfl⟩
  have inc:finitePart b≤op b:=LinearPMap.domRestrict_le
  have hv(n:ℕ):finitePart b ⟨b n,hm n⟩=onMode b n:=
    (inc.2 (y:=⟨b n,mode_mem b n⟩) rfl).trans (mode_eval b n)
  apply le_antisymm (adjoint_from_modes b _ hd hm hv)
  apply LinearPMap.IsFormalAdjoint.le_adjoint hd
  intro x y
  rw [LinearPMap.apply_comp_inclusion inc x]
  exact formal b _ y
#print axioms formal
#print axioms selfAdjoint
#print axioms finite_adjoint
end
end LQG.Canonical.SingleLoop.Maximal
