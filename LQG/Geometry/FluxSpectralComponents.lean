import LQG.Geometry.FluxSpectralLevels
/-! Construct the components of EVERY magnetic wave in the partial
flux eigenspaces, by descending Newton elimination. This is an explicit
operator decomposition, not an inference about the size of a hand-built
basis. Exterior degree-of-freedom labels remain arbitrary. -/
namespace LQG.Geometry.FluxSpectralComponents
open Lean.Grind
open LQG.Geometry.CutSingletPolynomial LQG.Geometry.CollectivePairShift
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.FluxSpectralLevels
open LQG.Geometry.CutBondCrossings LQG.Geometry.TwoRayCoherentIntertwiner
variable {A R:Type} [DecidableEq A] [Field R]
attribute [local instance] Semiring.natCast

theorem sum_diff {T:Type} (t:List T) (f g:T→R) :
    (t.map (fun x=>f x-g x)).sum=(t.map f).sum-(t.map g).sum := by
  induction t with
  | nil => simp;grind
  | cons q t ih => simp [ih];grind
theorem M_diff (k:Nat) (v:List A) (f g:Wf A R) :
    M k v (fun s=>f s-g s)=fun s=>M k v f s-M k v g s := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    funext s
    have ha (a b:A) (y z:Wf A R) : anti a b (fun c=>y c-z c) s=anti a b y s-anti a b z s := by
      unfold anti;grind
    simp only [M,ih,ha,sum_diff]
theorem M_scale (k:Nat) (v:List A) (a:R) (f:Wf A R) :
    M k v (fun s=>a*f s)=fun s=>a*M k v f s := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => funext s;simp only [M,ih,anti_scale,sum_out_factor]

def top (v:List A) (k:Nat) (f:Wf A R) : Wf A R := fun s=>(diagonal v.length k)⁻¹*M k v f s
def residual (v:List A) (k:Nat) (f:Wf A R) : Wf A R := fun s=>f s-top v k f s
def components (v:List A) : Nat→Wf A R→List (Nat×Wf A R)
  | 0,_=>[]
  | k+1,f=>(k,top v k f)::components v k (residual v k f)

theorem top_eigen (k:Nat) (v:List A) (hd:v.Nodup) (f:Wf A R)
    (h:∀s,M (k+1) v f s=0) (s:Config A) :
    L v (top v k f) s=level k v.length*top v k f s := by
  have hh:=operator_step k v hd f s
  rw [h] at hh;unfold top;rw [L_scale];grind

theorem residual_killed (inj:Function.Injective (fun (n:Nat)=>(n:R))) (k:Nat) (v:List A)
    (hd:v.Nodup) (hk:k+k≤v.length) (f:Wf A R) (h:∀s,M (k+1) v f s=0) (s:Config A) :
    M k v (residual v k f) s=0 := by
  have he:=eigenvalues_marked k v hd (top v k f) (level k v.length) (top_eigen k v hd f h) s
  change M k v (top v k f) s=diagonal v.length k*top v k f s at he
  have hd':=Field.mul_inv_cancel (diag_nonzero inj hk)
  unfold residual;rw [M_diff];dsimp only;rw [he];unfold top;grind

theorem split_valid (inj:Function.Injective (fun (n:Nat)=>(n:R))) (v:List A) (hd:v.Nodup)
    (h:Nat) (hr:h≤v.length/2+1) (f:Wf A R) (hz:∀s,M h v f s=0) :
    (∀s,((components v h f).map (fun p=>p.2 s)).sum=f s) ∧
    (∀p∈components v h f,∀s,L v p.2 s=level p.1 v.length*p.2 s) := by
  induction h generalizing f with
  | zero =>
    constructor
    · intro s;simpa [components,M] using (hz s).symm
    · simp [components]
  | succ k ih =>
    have ht:=top_eigen k v hd f hz
    have hs:=ih (by omega) (residual v k f) (residual_killed inj k v hd (by omega) f hz)
    constructor
    · intro s;simp only [components,List.map_cons,List.sum_cons,hs.1,residual];grind
    · intro p hp s
      rcases List.mem_cons.mp hp with rfl|h0
      · exact ht _
      · exact hs.2 _ h0 s

theorem full_split (inj:Function.Injective (fun (n:Nat)=>(n:R))) (v:List A) (hd:v.Nodup) (f:Wf A R) :
    (∀s,((components v (v.length/2+1) f).map (fun p=>p.2 s)).sum=f s) ∧
    (∀p∈components v (v.length/2+1) f,∀s,L v p.2 s=level p.1 v.length*p.2 s) :=
  split_valid inj v hd _ (Nat.le_refl _) f (fun s=>exhausted _ _ (by omega) f s)
#print axioms residual_killed
#print axioms full_split
end LQG.Geometry.FluxSpectralComponents
