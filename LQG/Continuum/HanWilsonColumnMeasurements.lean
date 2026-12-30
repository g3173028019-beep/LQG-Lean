import LQG.Continuum.HanWilsonPerimeterGate
import LQG.Continuum.HanStaggeredCenterCore
/-! Literal traversal of the bottom, right, reversed top and reversed
left lists of links. An individual transverse-product Haar translation
can detect precisely the projected frequency of each column of links. -/
namespace LQG.Continuum.WilsonSurface
open HanStaggered (par)
def ix (n k:Nat):Fin (n+1):=⟨k%(n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩
abbrev Link (W H:Nat):=(Site W H×Dir)×Bool
def row (W H w y:Nat)(back:Bool):List (Link W H):=
 (List.range w).map (fun k=>(((ix W k,ix H y),.x),back))
def col (W H h x:Nat)(back:Bool):List (Link W H):=
 (List.range h).map (fun k=>(((ix W x,ix H k),.y),back))
def path (W H r c:Nat):List (Link W H):=
 row W H r 0 false ++ col W H c r false ++ (row W H r c true).reverse ++ (col W H c 0 true).reverse
def walks {W H}(L:List (Link W H))(s:Site W H)(i:Dir):Nat:=
 L.countP (fun e=>oneEdge s i e.1.1 e.1.2)
private theorem ix_eq {n k}(h:k<n+1)(s:Fin (n+1)):ix n k=s ↔ k=s.val:=by
 rw [Fin.ext_iff];change k%(n+1)=s.val ↔ k=s.val;rw [Nat.mod_eq_of_lt h]
private theorem visits {n r}(h:r ≤ n+1)(s:Fin (n+1)):
 (List.range r).countP (fun k=>decide (ix n k=s))=if s.val<r then 1 else 0:=by
 calc _=(List.range r).countP (fun k=>k==s.val):=by
       apply List.countP_congr;intro k hk;have z:=List.mem_range.mp hk
       simp [ix_eq (show k<n+1 by omega) s]
      _=_:=by rw [←List.count_eq_countP,List.count_range]
theorem row_same {W H w y}(h:w ≤ W+1)(b:Bool)(s:Site W H):
 walks (row W H w y b) s .x=if s.1.val<w ∧ s.2=ix H y then 1 else 0:=by
 rcases s with ⟨x,z⟩;by_cases e:ix H y=z
 · subst z;simpa [walks,row,oneEdge,Function.comp_def,Prod.mk.injEq] using visits h x
 · simp [walks,row,oneEdge,Function.comp_def,Prod.mk.injEq,e,Ne.symm e]
theorem col_same {W H h x}(z:h ≤ H+1)(b:Bool)(s:Site W H):
 walks (col W H h x b) s .y=if s.2.val<h ∧ s.1=ix W x then 1 else 0:=by
 rcases s with ⟨u,v⟩;by_cases e:ix W x=u
 · subst u;simpa [walks,col,oneEdge,Function.comp_def,Prod.mk.injEq] using visits z v
 · simp [walks,col,oneEdge,Function.comp_def,Prod.mk.injEq,e,Ne.symm e]
@[simp] theorem row_cross (W H w y)(b)(s:Site W H):walks (row W H w y b) s .y=0:=by
 simp [walks,row,oneEdge,Function.comp_def]
@[simp] theorem col_cross (W H h x)(b)(s:Site W H):walks (col W H h x b) s .x=0:=by
 simp [walks,col,oneEdge,Function.comp_def]
@[simp] theorem walk_append {W H}(A B:List (Link W H))(s:Site W H)(i:Dir):
 walks (A++B) s i=walks A s i+walks B s i:=List.countP_append
@[simp] theorem walk_reverse {W H}(A:List (Link W H))(s:Site W H)(i:Dir):
 walks A.reverse s i=walks A s i:=List.countP_reverse
private theorem two (p a b:Bool):
 par ((if p && a then 1 else 0)+(if p && b then 1 else 0))= (p && (a ^^ b)):=by decide +revert
private theorem ix_eqv {n}(s:Fin (n+1))(k):s=ix n k ↔ s.val=k%(n+1):=Fin.ext_iff
theorem path_x {W H r c}(hr:r ≤ W+1)(s:Site W H):
 par (walks (path W H r c) s .x)=horizontal r c s:=by
 simp only [path,walk_append,walk_reverse,col_cross,row_same hr,Nat.add_zero,ix_eqv,Nat.zero_mod]
 simpa [horizontal] using two (decide (s.1.val<r)) (decide (s.2.val=0)) (decide (s.2.val=c%(H+1)))
theorem path_y {W H r c}(hc:c ≤ H+1)(s:Site W H):
 par (walks (path W H r c) s .y)=vertical r c s:=by
 simp only [path,walk_append,walk_reverse,row_cross,col_same hc,Nat.zero_add,Nat.add_zero,ix_eqv,Nat.zero_mod]
 simpa [vertical,Bool.xor_comm] using two (decide (s.2.val<c)) (decide (s.1.val=r%(W+1))) (decide (s.1.val=0))

theorem four_incidence (a b c d:Bool):par (a.toNat+b.toNat+c.toNat+d.toNat)=
 (a ^^ b ^^ c ^^ d):=by decide +revert
theorem par_add (a b:Nat):par (a+b)=(par a ^^ par b):=by
 unfold par;rw [Nat.add_mod]
 by_cases h:a%2=0 <;> by_cases k:b%2=0
 · simp [h,k]
 · have E:b%2=1:=by omega
   simp [h,E]
 · have E:a%2=1:=by omega
   simp [E,k]
 · have E:a%2=1:=by omega
   have F:b%2=1:=by omega
   simp [E,F]
theorem detects_odd (j a b:Nat)(odd:par j=true)(different:par a≠par b):
 par (j*a+b)=true:=by
 rw [par_add,HanStaggered.product_parity,odd];cases pa:par a <;> cases pb:par b <;> simp_all
#print axioms path_x
#print axioms path_y
#print axioms detects_odd
end LQG.Continuum.WilsonSurface
