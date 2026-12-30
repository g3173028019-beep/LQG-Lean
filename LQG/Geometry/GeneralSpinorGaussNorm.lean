import LQG.Geometry.CoherentMatchingMultilinear
/-! Exact finite-spin Haar singlet matrix element on arbitrary decomposable
packets of 2n spin-halves. Setting each bra to the conjugate of its ket
turns the result into a *positive sum of products of squared spinor
brackets*. Repeating spinors within legs gives the tensor-power realization
of arbitrary integer or half-integer edge labels. The only normalization
factor is (n+1)!, the same as the full magnetic projector. -/
namespace LQG.Geometry.GeneralSpinorGaussNorm
open Lean.Grind
open LQG.Geometry.AllHalfProjectorCoefficients
open LQG.Geometry.AllHalfMagneticProjector
open LQG.Geometry.AllHalfMatchingResolution
open LQG.Geometry.CoherentMatchingTensor
open LQG.Geometry.CoherentMatchingMultilinear
variable {R:Type} [CommRing R]

theorem insert_balanced (n:Nat) (p:BitPair) (t:Word) (h:BitPair×Word)
    (hm:h∈holes t) (he:h.1=opposite p) (hb:balanced n h.2) : balanced (n+1) (p::t) := by
  have hc:=remove_pair p t h hm he
  have hl:=total (p::t)
  have hr:=total h.2
  have heu:diagN p+offN p=1 := by unfold diagN offN;split <;> decide
  unfold balanced left right l at *
  omega

private theorem mapped_zeros {A:Type} (xs:List A) : (xs.map (fun _=>(0:Int))).sum=0 := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem external_blocks_zero (n:Nat) (v:Word) (hb:¬balanced n v) : matchKernel n v=0 := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => exact False.elim (hb ⟨rfl,rfl,rfl⟩)
    | cons h t => simp [matchKernel]
  | succ n ih =>
    cases v with
    | nil => rfl
    | cons p t =>
      have eq:(holes t).map (fun h=>eps p.1 h.1.1*eps p.2 h.1.2*matchKernel n h.2)=
          (holes t).map (fun _=>(0:Int)) := by
        apply List.map_congr_left
        intro h hm
        rw [eps_rule]
        by_cases he:h.1=opposite p
        · rw [ih _ (fun h0=>hb (insert_balanced _ _ _ _ hm he h0))]
          simp
        · simp [he]
      rw [matchKernel,eq,mapped_zeros]

instance (n:Nat) (v:Word) : Decidable (balanced n v) :=
  inferInstanceAs (Decidable (v.length=n+n ∧ left v=n ∧ right v=n))
def entry (n:Nat) (v:Word) := if balanced n v then coeff n (l v) else 0

theorem entry_eq (n:Nat) (v:Word) : entry n v=matchKernel n v := by
  by_cases h:balanced n v
  · simp [entry,h,matching_is_full_kernel n v h]
  · simp [entry,h,external_blocks_zero n v h]

attribute [local instance] Ring.intCast
/-- Direct sum over actual magnetic matrix entries: every site contributes
all four independent bra/ket choices; pre holds only their already chosen
values. No matching, determinant, or Haar formula occurs in this definition. -/
def magneticElement (n:Nat) : Word→List (Site R)→R
  | pre,[] => (entry n pre:R)
  | pre,d::t =>
    d (false,false)*magneticElement n (pre++[(false,false)]) t+
    d (false,true)*magneticElement n (pre++[(false,true)]) t+
    (d (true,false)*magneticElement n (pre++[(true,false)]) t+
    d (true,true)*magneticElement n (pre++[(true,true)]) t)

theorem magnetic_is_haf (n:Nat) (pre:Word) (ds:List (Site R)) :
    magneticElement n pre ds=haf bond n (pre.map basis++ds) := by
  induction ds generalizing pre with
  | nil => simp [magneticElement,entry_eq,basis_value]
  | cons d t ih =>
    have h:=coordinate_expansion (fun x=>haf bond n (pre.map basis++x::t))
      (linear_at n (pre.map basis) t) d
    simp only [magneticElement,ih,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc,List.cons_append,List.nil_append]
    exact h.symm

/-- Multiply the desired normalized singlet amplitude by (n+1)!.
The LHS uses precisely the matrix entries proved by RK=0 and K+XR=(n+1)!I;
the RHS is a perfect-matching sum of products of actual 2×2 determinants. -/
theorem arbitrary_spinor_element (n:Nat) (z:List (Spinor R×Spinor R)) :
    magneticElement n [] (z.map (fun p=>tensor p.1 p.2))=
    haf (fun p q : Spinor R×Spinor R=>bracket p.1 q.1*bracket p.2 q.2) n z := by
  rw [magnetic_is_haf];simp only [List.map_nil,List.nil_append,haf_map,bond_tensor]

#print axioms external_blocks_zero
#print axioms arbitrary_spinor_element
end LQG.Geometry.GeneralSpinorGaussNorm
