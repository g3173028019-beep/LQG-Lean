import LQG.Canonical.SingleLoopGap
/-! Closed graph of the full one-loop form norm. The two output
coordinates are genuine square-summable expansions of R_total and I;
they are kept independent rather than combining or projecting them.
The positive-spin class-function Hilbert space is used for each copy. -/
namespace LQG.Canonical.SingleLoop.FormGraph
noncomputable section
open FullForm LQG.Kinematics
open scoped InnerProductSpace
abbrev out:=WithLp 2 (K×K)
abbrev ambient:=WithLp 2 (K×out)
abbrev first:ambient→L[ℂ] K:=WithLp.fstL 2 ℂ K out
abbrev second:ambient→L[ℂ] K:=(WithLp.fstL 2 ℂ K K).comp (WithLp.sndL 2 ℂ K out)
abbrev third:ambient→L[ℂ] K:=(WithLp.sndL 2 ℂ K K).comp (WithLp.sndL 2 ℂ K out)
def co(n:ℕ):K→L[ℂ]ℂ:=innerSL ℂ (b n)
def ph(n:ℕ):K→L[ℂ]ℂ:=(-Complex.I)^n •co n
theorem co_apply(n:ℕ)(x:K):co n x=b.repr x n:=by rw [HilbertBasis.repr_apply_apply];rfl
theorem ph_apply(n:ℕ)(x:K):ph n x=wave x n:=by simp only [ph,smul_apply,smul_eq_mul,co_apply,wave,twist]
def rrow(β:ℝ):ℕ→K→L[ℂ]ℂ
  | 0 => (3/4:ℂ) •ph 1+((lam β:ℂ)*(L 0:ℂ)) •ph 0
  | n+1 => (3/4:ℂ) •(ph n+ph (n+2))+((lam β:ℂ)*(L (n+1):ℂ)) •ph (n+1)
def irow:ℕ→K→L[ℂ]ℂ
  | 0 => (Complex.I*(hop 0:ℂ)) •ph 1
  | n+1 => -Complex.I •((hop n:ℂ) •ph n-(hop (n+1):ℂ) •ph (n+2))
theorem rrow_apply(β:ℝ)(n:ℕ)(x:K):rrow β n x=R β (wave x) n:=by
  cases n <;>simp only [rrow,add_apply,smul_apply,
    smul_eq_mul,ph_apply,R,real0,real_succ,lor] <;>ring
theorem irow_apply(n:ℕ)(x:K):irow n x=imagPart (wave x) n:=by
  cases n <;>simp only [irow,sub_apply,smul_apply,
    smul_eq_mul,ph_apply,imag0,imag_succ]
def req(β:ℝ)(n:ℕ):ambient→L[ℂ]ℂ:=(co n).comp second-(rrow β n).comp first
def ieq(n:ℕ):ambient→L[ℂ]ℂ:=(co n).comp third-(irow n).comp first
def space(β:ℝ):Submodule ℂ ambient:=(⨅n,(req β n).ker)⊓(⨅n,(ieq n).ker)
theorem spec(β:ℝ)(z:ambient):z∈space β↔
    (∀n,b.repr (second z) n=R β (wave (first z)) n) ∧
    (∀n,b.repr (third z) n=imagPart (wave (first z)) n):=by
  simp only [space,Submodule.mem_inf,Submodule.mem_iInf,req,ieq,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    sub_apply,ContinuousLinearMap.comp_apply,co_apply,rrow_apply,irow_apply,sub_eq_zero]
theorem closed(β:ℝ):IsClosed (space β:Set ambient):=by
  have e:(space β:Set ambient)=(⋂n,((req β n).ker:Set ambient))∩(⋂n,((ieq n).ker:Set ambient)):=by
    ext z;simp [space,Submodule.mem_iInf]
  rw [e];exact (isClosed_iInter fun n=>(req β n).isClosed_ker).inter (isClosed_iInter fun n=>(ieq n).isClosed_ker)
instance (β:ℝ):CompleteSpace (space β):=(closed β).completeSpace_coe
def incl(β:ℝ):space β→L[ℂ]K:=first.comp (space β).subtypeL
theorem incl_injective(β:ℝ):Function.Injective (incl β):=by
  intro a c eq
  have ap:=(spec β a).mp a.property
  have cp:=(spec β c).mp c.property
  change first (a:ambient)=first (c:ambient) at eq
  have s:second (a:ambient)=second (c:ambient):=by
    apply b.repr.injective;ext n;rw [ap.1,cp.1,eq]
  have t:third (a:ambient)=third (c:ambient):=by
    apply b.repr.injective;ext n;rw [ap.2,cp.2,eq]
  apply Subtype.ext;apply WithLp.ofLp_injective;apply Prod.ext eq
  apply WithLp.ofLp_injective;exact Prod.ext s t
theorem mass_co(x:K):mass (b.repr x)=‖x‖^2:=by
  simpa only [mass,HilbertBasis.repr_apply_apply] using b.tsum_norm_inner_sq x
theorem norm_eq(β:ℝ)(z:space β):‖z‖^2=‖incl β z‖^2+energy β (wave (incl β z)):=by
  obtain ⟨hr,hi⟩:=(spec β z).mp z.property
  have a:sqsum (b.repr (second (z:ambient))):=by
    simpa only [sqsum,HilbertBasis.repr_apply_apply] using (b.hasSum_norm_inner_sq (second (z:ambient))).summable
  have c:sqsum (b.repr (third (z:ambient))):=by
    simpa only [sqsum,HilbertBasis.repr_apply_apply] using (b.hasSum_norm_inner_sq (third (z:ambient))).summable
  change ‖(z:ambient)‖^2=‖first (z:ambient)‖^2+energy β (wave (first (z:ambient)))
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change _+(‖second (z:ambient)‖^2+‖third (z:ambient)‖^2)=_
  rw [←mass_co (second (z:ambient)),←mass_co (third (z:ambient))]
  unfold mass energy q;rw [←a.tsum_add c]
  congr 1;apply tsum_congr;intro n;rw [hr,hi]
#print axioms closed
#print axioms incl_injective
#print axioms norm_eq
end
end LQG.Canonical.SingleLoop.FormGraph
