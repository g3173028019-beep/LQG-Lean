import LQG.Geometry.ComplexFrameProjection
import LQG.Geometry.TwoRayCoherentIntertwiner
/-! Boundary of the stable coherent polyhedron locus. If exactly half the
slots have a common ket spinor, the projected ray forgets *all* other ket
directions, not just a common rescaling or rotation. Its suppression
amplitude is a product of spinor determinants. Arbitrary spectator bra
spinors test every actual magnetic coefficient. -/
namespace LQG.Geometry.SaturatedHaarRay
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.ComplexFrameProjection
open LQG.Geometry.TwoRayCoherentIntertwiner
open LQG.Geometry.CoherentMatchingMultilinear (add_lists)
variable {A B R:Type} [CommRing R]
attribute [local instance] Ring.intCast

def left (xs:List A) : List (Sum A B) := xs.map .inl
def right (ys:List B) : List (Sum A B) := ys.map .inr
def slots (xs:List A) (ys:List B) := left xs ++ right ys

theorem paired_step (b:Sum A B→Sum A B→R) (hb:∀x y,b (.inl x) (.inl y)=0)
    (n:Nat) (x:A) (p:List A) (t:List B) :
    haf b (n+1) (slots (x::p) t)=
    ((holesG t).map (fun j=>b (.inl x) (.inr j.1)*haf b n (slots p j.2))).sum := by
  simp only [slots,left,right,List.map_cons,List.cons_append,haf,holesG_append,holesG_map,
    List.map_append,List.map_map,Function.comp_def,add_lists,hb,Semiring.zero_mul]
  have zero_fold (v:List (A×List A)) : (v.map (fun _=>(0:R))).sum=0 := by
    induction v with
    | nil=>rfl
    | cons q qs ih=>simp only [List.map_cons,List.sum_cons,ih,AddCommMonoid.zero_add]
  rw [zero_fold,AddCommMonoid.zero_add]

theorem hole_length (t:List B) (j:B×List B) (hj:j∈holesG t):j.2.length+1=t.length := by
  induction t generalizing j with
  | nil=>simp [holesG] at hj
  | cons x t ih=>
    simp only [holesG,List.mem_cons,List.mem_map] at hj
    rcases hj with rfl|⟨k,hk,rfl⟩
    · simp
    · have h:=ih _ hk;simp only [List.length_cons];omega

/-- Exactly n left slots exhaust their n right partners. Thus the bonds
between two right slots never contribute, even when they are nonzero. -/
theorem saturated_factor (b b₀:Sum A B→Sum A B→R) (c:B→R)
    (hb:∀x y,b (.inl x) (.inl y)=0) (hb₀:∀x y,b₀ (.inl x) (.inl y)=0)
    (cross:∀x y,b (.inl x) (.inr y)=c y*b₀ (.inl x) (.inr y))
    (n:Nat) (p:List A) (t:List B) (hp:p.length=n) (ht:t.length=n):
    haf b n (slots p t)=scaled c t*haf b₀ n (slots p t) := by
  induction n generalizing p t with
  | zero=>
    rw [List.length_eq_zero_iff.mp hp,List.length_eq_zero_iff.mp ht]
    simp [slots,left,right,scaled,haf];grind
  | succ n ih=>
    cases p with
    | nil=>simp at hp
    | cons x p=>
      rw [paired_step b hb,paired_step b₀ hb₀,←sum_left]
      apply congrArg List.sum;apply List.map_congr_left
      intro j hj
      have hl:=hole_length _ _ hj
      have h:=ih p j.2 (by simpa using hp) (by omega)
      rw [cross,h]
      have e:=scale_hole c t j hj
      calc _ = (c j.1*scaled c j.2)*(b₀ (.inl x) (.inr j.1)*haf b₀ n (slots p j.2)) := by grind
           _ = _ := by rw [e]

def north : Spinor R := fun p=>if p then 0 else 1
def south : Spinor R := fun p=>if p then 1 else 0
def ray (u:Spinor R) (z:B→Spinor R) : Sum A B→Spinor R :=
  Sum.elim (fun _=>u) z

/-- The reference state is an extremal pair of maximal spins coupled
to a singlet. The bra is arbitrary; it need not factor by block. -/
theorem physical_boundary (n:Nat) (p:List A) (t:List B) (hp:p.length=n) (ht:t.length=n)
    (w:Sum A B→Spinor R) (u:Spinor R) (z:B→Spinor R) :
    polarized w (ray u z) n (slots p t)=
    scaled (fun q=>bracket u (z q)) t *
      polarized w (ray north (fun _=>south)) n (slots p t) := by
  rw [expand,expand]
  apply saturated_factor _ _ _ _ _ _ _ _ _ hp ht
  · intro x y;simp [ray,bracket];grind
  · intro x y;simp [ray,bracket,north];grind
  · intro x y;simp [ray,bracket,north,south];grind

/-- Arbitrary independent common bra and ket rays. Normalize the output
by (n+1)! to get 1/(n+1) times the product for each ket's norm squared.
No saddle, closure premise, or noncoincidence of the remaining rays. -/
theorem boundary_overlap (n:Nat) (p:List A) (t:List B) (hp:p.length=n) (ht:t.length=n)
    (U u:Spinor R) (Z z:B→Spinor R) :
    polarized (ray U Z) (ray u z) n (slots p t)=
     (LQG.Geometry.AllHalfProjectorCoefficients.fac n:R)*
      scaled (fun q=>bracket U (Z q)) t*scaled (fun q=>bracket u (z q)) t := by
    rw [physical_boundary n p t hp ht]
    have symm (w z:Sum A B→Spinor R):polarized w z n (slots p t)=polarized z w n (slots p t) := by
      rw [expand,expand]
      congr 1;funext i j;grind
    rw [symm,physical_boundary n p t hp ht]
    let tag:Sum A B→Bool:=Sum.elim (fun _=>false) (fun _=>true)
    let us:Bool→Spinor R:=fun b=>if b then south else north
    have refE:(ray north (fun _:B=>south) : Sum A B→Spinor R)=us∘tag := by
      funext a;cases a <;> rfl
    let v:=(slots p t).map tag
    have mapsL (a:List A) : (left (B:=B) a).map tag=List.replicate a.length false := by
      induction a with
      | nil=>rfl
      | cons x xs ih=>simp only [left,List.map_cons,List.length_cons,List.replicate_succ] at ih ⊢;rw [ih];rfl
    have mapsR (a:List B) : (right (A:=A) a).map tag=List.replicate a.length true := by
      induction a with
      | nil=>rfl
      | cons x xs ih=>simp only [right,List.map_cons,List.length_cons,List.replicate_succ] at ih ⊢;rw [ih];rfl
    have vm:v=List.replicate n false++List.replicate n true := by
      simp only [v,slots,List.map_append,mapsL,mapsR,hp,ht]
    have hc:v.length=n+n ∧ v.count true=n := by simp [vm,List.count_replicate]
    have h:=arbitrary_two_ray n v us us
    simp only [hc.1,hc.2,decide_true,ite_true,and_self] at h
    have pick:bracket (us false) (us true)=(1:R) := by simp [us,north,south,bracket];grind
    simp only [pick,Semiring.one_mul,Semiring.one_pow,Semiring.mul_one] at h
    rw [refE]
    have h₀:polarized (us∘tag) (us∘tag) n (slots p t)=(LQG.Geometry.AllHalfProjectorCoefficients.fac n:R) := by
      simpa only [polarized,payload,v,List.map_map,Function.comp_def] using h
    rw [h₀];grind

#print axioms physical_boundary
#print axioms boundary_overlap
end LQG.Geometry.SaturatedHaarRay
