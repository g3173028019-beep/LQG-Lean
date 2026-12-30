import LQG.Geometry.HalfSpinActual

/-! An explicit gauge-invariant local coarse-channel test, inspired by
the refinement/compression issue in Assanioussi–Zeiß 2608.31152v1.
Four actual spin-½ edges: retain the spin-one fusion channel of the
first two. Both retained and omitted states are physical Gauss singlets.
This is one fixed Clebsch–Gordan channel, not the full tagged (n,p)
refinement map or a solution of that paper's RG flow. -/
namespace LQG.Canonical.CoarseTetra
noncomputable section
open Matrix Finset LQG.Geometry.TetraGrasp LQG.Geometry.PauliGrasp
open LQG.Geometry.SingletKernel LQG.Geometry.HalfSpinActual
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
def pack (u v:ℂ):B→ℂ:=toState (sample (pair u v))
def S:B→ℂ:=pack 1 0
def Tt:B→ℂ:=pack (-1) 2
def q:=grasp (geomLegs n) (0,1,2)
/-- Exchange only the two selected fundamental magnetic legs. -/
def swap (f:B→ℂ) (s:B):ℂ:=f (s ∘ Equiv.swap (0:Fin 4) 1)
/-- Orthogonal spin-one-channel projection for two identical half-spins. -/
def proj (f:B→ℂ):B→ℂ:=fun s=>(f s+swap f s)/2
theorem swap_pack (u v:ℂ):swap (pack u v)=pack (-u-v) v:=by
  funext s
  simp [swap,pack,toState,sample,pair,eps,Function.comp_apply,Equiv.swap_apply_def]
  ring
theorem swap_twice (w:B→ℂ):swap (swap w)=w:=by
  funext s;unfold swap
  congr 1;funext i;simp
theorem selfadjoint_involution (u v:B→ℂ):(∑s,star (swap u s)*v s)=∑s,star (u s)*swap v s:=by
  let f (s:B):B:=s ∘ Equiv.swap (0:Fin 4) 1
  have hf (s:B):f (f s)=s:=by funext i;simp [f]
  let e:B≃B:=⟨f,f,hf,hf⟩
  have he:=(Equiv.sum_comp e (fun s=>star (u s)*v (f s)))
  change (∑s,star (u (f s))*v (f (f s)))=∑s,star (u s)*v (f s) at he
  simp_rw [hf] at he
  exact he
theorem turns (z:ℂ) (f:B→ℂ):proj (z • f)=z •proj f:=by
  funext s;simp [proj,swap];ring
theorem idempotent (f:B→ℂ):proj (proj f)=proj f:=by
  funext s;have h:=congrFun (swap_twice f) s
  change ((f s+swap f s)/2+(swap f s+swap (swap f) s)/2)/2=(f s+swap f s)/2
  rw [h];ring
theorem channels:proj S=0 ∧ proj Tt=Tt:=by
  have hs:swap S= -S:=by rw [S,swap_pack];funext s;simp [pack,toState,sample,pair] <;> ring
  have ht:swap Tt=Tt:=by rw [Tt,swap_pack];norm_num
  constructor
  · funext s;simp [proj,congrFun hs s]
  · funext s;rw [proj,congrFun ht s];ring
theorem physical:gauss (geomLegs n) S ∧ gauss (geomLegs n) Tt:=
  ⟨actual_gauss _ (pair_closed _ _),actual_gauss _ (pair_closed _ _)⟩
theorem retained_nonzero:Tt≠0:=by
  intro h;have eq:=congrFun h (![(0:Fin 2),0,1,1]:B)
  norm_num [Tt,pack,toState,sample,pair,eps,basis,bOf] at eq
theorem q_pack (u v:ℂ):q*ᵥpack u v=pack (Complex.I/4*(-u-2*v)) (Complex.I/4*(2*u+v)):=by
  unfold q pack
  rw [actual_triple_exact,←eval_triple,Q_pair]
theorem mixing:q*ᵥS=(Complex.I/4) •Tt ∧ q*ᵥTt=(-3*Complex.I/4) •S:=by
  constructor <;> unfold S Tt <;> rw [q_pack] <;> funext s <;> simp [pack,toState,sample,pair] <;> ring
def compressed (f:B→ℂ):B→ℂ:=proj (q*ᵥproj f)
theorem coarse_zero:compressed Tt=0:=by
  simp only [compressed,channels.2,mixing.2,turns,channels.1,smul_zero]
theorem loss:proj ((q*q)*ᵥproj Tt)=(3/16:ℂ) •Tt ∧ compressed (compressed Tt)=0:=by
  constructor
  · rw [channels.2,←mulVec_mulVec,mixing.2,mulVec_smul,mixing.1,smul_smul,turns,channels.2]
    congr 1;linear_combination -(3/16:ℂ)*Complex.I_sq
  · have hz:proj (0:B→ℂ)=0:=by funext s;simp [proj,swap]
    rw [coarse_zero,compressed,hz,mulVec_zero,hz]
#print axioms selfadjoint_involution
#print axioms physical
#print axioms loss
end
end LQG.Canonical.CoarseTetra
