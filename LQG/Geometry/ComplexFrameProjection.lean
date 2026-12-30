import LQG.Geometry.GeneralSpinorGaussNorm

/-! SL(2,C), not merely SU(2), acting *on the kets* leaves the exact
magnetic Haar output unchanged. This is a statement about every magnetic
component and every polarized bra, not just a nonvanishing determinant
criterion. Normalizing the individually transformed spinors changes the
output solely by the product of their normalizations. -/
namespace LQG.Geometry.ComplexFrameProjection
open Lean.Grind
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.GeneralSpinorGaussNorm
variable {R:Type} [CommRing R]

structure Frame (R:Type) where
  a:R
  b:R
  c:R
  d:R

def det (g:Frame R) := g.a*g.d-g.b*g.c
def act (g:Frame R) (u:Spinor R) : Spinor R := fun s=>
  if s then g.c*u false+g.d*u true else g.a*u false+g.b*u true

theorem det_transform (g:Frame R) (u v:Spinor R) :
  bracket (act g u) (act g v)=det g*bracket u v := by
  simp [bracket,act,det];grind

def payload {A:Type} (w z:A→Spinor R) (s:List A) := s.map (fun p=>tensor (w p) (z p))
def polarized {A:Type} (w z:A→Spinor R) (n:Nat) (s:List A) :=
  magneticElement n [] (payload w z s)
theorem expand {A:Type} (w z:A→Spinor R) (n:Nat) (s:List A):
  polarized w z n s=haf (fun p q=>bracket (w p) (w q)*bracket (z p) (z q)) n s := by
  have h:=arbitrary_spinor_element n (s.map (fun p=>(w p,z p)))
  simpa [polarized,payload,haf_map,Function.comp_def] using h

def smul (c:R) (x:Spinor R) : Spinor R := fun p=>c*x p
def scaled {A:Type} (c:A→R) (s:List A) : R := (s.map c).prod
theorem scale_hole {A:Type} (c:A→R) (s:List A) (h:A×List A) (H:h∈holesG s):
  c h.1*scaled c h.2=scaled c s := by
  induction s generalizing h with
  | nil => simp [holesG] at H
  | cons p t ih =>
    simp only [holesG,List.mem_cons,List.mem_map] at H
    rcases H with rfl|⟨q,hq,rfl⟩
    · simp [scaled]
    · have eq:=ih q hq
      simp only [scaled,List.map_cons,List.prod_cons] at eq ⊢
      grind

theorem sum_left {A:Type} (c:R) (v:List A) (f:A→R) :
  (v.map (fun p=>c*f p)).sum=c*(v.map f).sum := by
  induction v with
  | nil=>simp;grind
  | cons h t ih=>simp [ih];grind

/-- Common GL factor and independent external spinor amplitudes.
Even wrong-length inputs are admitted: both sides then vanish. -/
theorem haf_scaled {A:Type} (b:A→A→R) (c:A→R) (g:R) (n:Nat) (s:List A) :
  haf (fun p q=>g*c p*c q*b p q) n s=g^n*scaled c s*haf b n s := by
  induction n generalizing s with
  | zero=>cases s <;> simp [haf,scaled] <;> grind
  | succ n ih=>
    cases s with
    | nil=>simp [haf];grind
    | cons x t=>
      simp only [haf]
      rw [←sum_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro h H
      rw [ih]
      have E:=scale_hole c t h H
      simp only [scaled,List.map_cons,List.prod_cons,Semiring.pow_succ] at E ⊢
      calc _ = g^n*g*c x*(c h.1 * (List.map c h.2).prod)*(b x h.1*haf b n h.2) := by grind
           _ = _ := by rw [E];grind

theorem local_scale (a b:R) (u v:Spinor R):bracket (smul a u) (smul b v)=a*b*bracket u v := by
  unfold smul bracket;grind

/-- Independent bra and ket transformations; only the two determinants
appear, each once for each matched pair of constituent slots. -/
theorem frame_law {A:Type} (h g:Frame R) (a c:A→R) (w z:A→Spinor R) (n:Nat) (s:List A) :
  polarized (fun p=>smul (a p) (act h (w p))) (fun p=>smul (c p) (act g (z p))) n s=
  (det h*det g)^n*scaled (fun p=>a p*c p) s*polarized w z n s := by
  rw [expand,expand]
  have HB:
    (fun p q=>bracket (smul (a p) (act h (w p))) (smul (a q) (act h (w q)))*
              bracket (smul (c p) (act g (z p))) (smul (c q) (act g (z q))))=
    (fun p q=>(det h*det g)*(a p*c p)*(a q*c q)*(bracket (w p) (w q)*bracket (z p) (z q))) := by
    funext p q;rw [local_scale,local_scale,det_transform,det_transform];grind
  rw [HB,haf_scaled]

theorem ket_frame {A:Type} (g:Frame R) (hg:det g=1) (c:A→R) (w z:A→Spinor R) (n:Nat) (s:List A) :
  polarized w (fun p=>smul (c p) (act g (z p))) n s=scaled c s*polarized w z n s := by
  rw [expand,expand]
  have HB:
    (fun p q=>bracket (w p) (w q)*bracket (smul (c p) (act g (z p))) (smul (c q) (act g (z q))))=
    (fun p q=>(1:R)*c p*c q*(bracket (w p) (w q)*bracket (z p) (z q))) := by
    funext p q;rw [local_scale,det_transform,hg];grind
  rw [HB,haf_scaled];simp only [Semiring.one_pow,Semiring.one_mul]

#print axioms ket_frame
end LQG.Geometry.ComplexFrameProjection
