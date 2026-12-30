import LQG.Geometry.CollectivePairShift
import LQG.Geometry.MarkedBondHierarchy
/-! All-orders partial-flux Casimir polynomial in the *physical* magnetic
representation. Ordered disjoint marked contractions give a Newton basis
in L=m(m+2)/4−J_S². Its finite termination is a representation-theoretic
consequence, not an assumed fusion cutoff. -/
namespace LQG.Geometry.CutSingletPolynomial
open Lean.Grind
open LQG.Geometry.LabeledPauliEdges LQG.Geometry.CollectivePairShift
open LQG.Geometry.PacketRelabeling LQG.Geometry.CutBondCrossings
open LQG.Geometry.CoherentMatchingMultilinear LQG.Geometry.TwoRayCoherentIntertwiner
open LQG.Geometry.RayMultiplicity LQG.Geometry.CutPairRows
variable {A R:Type} [DecidableEq A] [CommRing R]
attribute [local instance] Semiring.natCast

def M : Nat→List A→Wf A R→Wf A R
  | 0,_,f=>f
  | k+1,v,f=>fun s=>((pairs v).map (fun j=>anti j.1 j.2.1 (M k j.2.2 f) s)).sum
def level (k m:Nat) : R := (k:R)*((m:R)-(k:R)+1)

theorem L_pairs (v:List A) (f:Wf A R) (s:Config A) :
    L v f s=((pairs v).map (fun j=>anti j.1 j.2.1 f s)).sum := by
  induction v with
  | nil => rfl
  | cons p t ih =>
    have h:(t.map (fun k=>anti p k f s))=(CoherentMatchingTensor.holesG t).map (fun j=>anti p j.1 f s) := by
      simpa only [List.map_map,Function.comp_def] using (congrArg (List.map (fun k=>anti p k f s)) (slots t)).symm
    simp only [L,pairs,List.map_append,List.map_map,Function.comp_def,add_lists,h,ih]

theorem L_scale (v:List A) (c:R) (f:Wf A R) (s:Config A) :
    L v (fun z=>c*f z) s=c*L v f s := by
  rw [L_pairs,L_pairs]
  simp only [anti_scale,sum_out_factor]

/-- Newton recurrence valid on every magnetic wave, including arbitrary
entanglement of the marked subset with exterior degrees of freedom. -/
theorem operator_step (k:Nat) (v:List A) (hd:v.Nodup) (f:Wf A R) (s:Config A) :
    L v (M k v f) s = M (k+1) v f s+level k v.length*M k v f s := by
  induction k generalizing v s with
  | zero => simp only [M,L_pairs,level];grind
  | succ k ih =>
    have hm:(pairs v).map (fun j=>L v (anti j.1 j.2.1 (M k j.2.2 f)) s)=
      (pairs v).map (fun j=>anti j.1 j.2.1 (M (k+1) j.2.2 f) s+
        level (k+1) v.length*anti j.1 j.2.1 (M k j.2.2 f) s) := by
      apply List.map_congr_left;intro j hj
      have hp:=pairs_perm v j hj
      have hn:=hp.nodup_iff.mp hd
      simp only [List.nodup_cons] at hn
      have hfun:L j.2.2 (M k j.2.2 f)=fun z=>M (k+1) j.2.2 f z+level k j.2.2.length*M k j.2.2 f z :=
        funext (fun z=>ih j.2.2 hn.2.2 z)
      have hl:(v.length:R)=(j.2.2.length:R)+2 := by
        have h:=congrArg (fun (u:Nat)=>(u:R)) hp.length_eq
        simp only [List.length_cons,Semiring.natCast_succ] at h;grind
      rw [single_shift _ hd _ hj,hfun,anti_add,anti_scale]
      simp only [level,Semiring.natCast_succ,hl];grind
    have h:=congrArg List.sum hm
    rw [sum_pieces,sum_out_factor] at h
    simpa only [M,L_many] using h

theorem exhausted (k:Nat) (v:List A) (hk:v.length<k+k) (f:Wf A R) (s:Config A) :
    M k v f s=0 := by
  induction k generalizing v s with
  | zero => omega
  | succ k ih =>
    have h:(pairs v).map (fun j=>anti j.1 j.2.1 (M k j.2.2 f) s)=
      (pairs v).map (fun _=>(0:R)) := by
      apply List.map_congr_left;intro j hj
      have hl:=(pairs_perm v j hj).length_eq
      simp only [List.length_cons] at hl
      have hh:j.2.2.length<k+k := by omega
      unfold anti;rw [ih j.2.2 hh,ih j.2.2 hh];grind
    simp only [M,h,const_sum];grind

def spectralPoly (m:Nat) (x:R) : Nat→R
  | 0 => 1
  | k+1 => (x-level k m)*spectralPoly m x k

theorem eigenvalues_marked (k:Nat) (v:List A) (hd:v.Nodup) (f:Wf A R) (x:R)
    (he:∀s,L v f s=x*f s) (s:Config A) : M k v f s=spectralPoly v.length x k*f s := by
  induction k generalizing s with
  | zero => simp [M,spectralPoly];grind
  | succ k ih =>
    have h:=operator_step k v hd f s
    have hi:M k v f=fun z=>spectralPoly v.length x k*f z:=funext ih
    rw [hi,L_scale,he] at h
    simp only [spectralPoly];grind

theorem actual_spectral_support (v:List A) (hd:v.Nodup) (f:Wf A R) (x:R)
    (he:∀s,L v f s=x*f s) (s:Config A) :
    spectralPoly v.length x (v.length/2+1)*f s=0 := by
  rw [←eigenvalues_marked _ v hd f x he];apply exhausted;omega

#print axioms operator_step
#print axioms actual_spectral_support
end LQG.Geometry.CutSingletPolynomial
