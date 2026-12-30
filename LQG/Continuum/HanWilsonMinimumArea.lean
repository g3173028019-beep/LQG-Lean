import LQG.Continuum.HanWilsonAreaProjection
/-! Exact finite periodic minimal area, not a flat competitor bound.
Arbitrary off-plane and self-overlapping four-dimensional fillings
are included by the projection theorem. The complementary sheet
matters for large contractible Wilson rectangles on a small torus. -/
namespace LQG.Continuum.WilsonSurface
private theorem perturb {A:Type}[DecidableEq A](xs:List A)(nd:xs.Nodup)(f g:A→Bool)(t:A)
 (away:∀z,z≠t→g z=f z):xs.countP g ≤ xs.countP f+1:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
  obtain ⟨fresh,nn⟩:=List.nodup_cons.mp nd
  rw [List.countP_cons,List.countP_cons]
  by_cases e:x=t
  · subst x
    have eq:xs.countP g=xs.countP f:=List.countP_congr (fun z h=>by
      rw [away z (fun eq=>fresh (eq ▸ h))])
    cases g t <;> cases f t <;> simp_all <;> omega
  · rw [away x e];have A:=ih nn;omega
private theorem budget {W H}(L:List (Face W H))(sites:List (Site W H))(nd:sites.Nodup):
 sites.countP (cover L) ≤ L.length:=by
 induction L with
 | nil=>simp [cover]
 | cons f fs ih=>
  have P:=perturb sites nd (cover fs) (cover (f::fs)) f.origin (by
    intro v ne;simp [cover,marked,Ne.symm ne])
  simp only [List.length_cons];omega

def cart {A B:Type}:List A→List B→List (A×B)
 | [],_=>[]
 | x::xs,ys=>ys.map (fun y=>(x,y)) ++ cart xs ys
private theorem mem_cart {A B:Type}(x:A)(y:B)(xs:List A)(ys:List B):
 (x,y)∈cart xs ys ↔ x∈xs ∧ y∈ys:=by
 induction xs with
 | nil=>simp [cart]
 | cons a xs ih=>simp [cart,ih];grind
private theorem nd_cart {A B:Type}(xs:List A)(ys:List B)(hx:xs.Nodup)(hy:ys.Nodup):
 (cart xs ys).Nodup:=by
 induction xs with
 | nil=>simp [cart]
 | cons x xs ih=>
  obtain ⟨nx,hn⟩:=List.nodup_cons.mp hx
  rw [cart,List.nodup_append]
  refine ⟨hy.map (fun y=>(x,y)) (fun a b h eq=>h (congrArg Prod.snd eq)),ih hn,?_⟩
  intro p hp q hq eq;subst q;obtain ⟨y,_,rfl⟩:=List.mem_map.mp hp
  exact nx ((mem_cart x y xs ys).mp hq).1
private theorem length_cart {A B:Type}(xs:List A)(ys:List B):
 (cart xs ys).length=xs.length*ys.length:=by
 induction xs with
 | nil=>simp [cart]
 | cons x xs ih=>simp [cart,ih,Nat.add_mul,Nat.add_comm]
private theorem prefix_count (n r:Nat):
 (List.finRange n).countP (fun z=>decide (z.val<r))=min n r:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [List.finRange_succ_last,List.countP_append,List.countP_map]
  change (List.finRange n).countP (fun z=>decide (z.val<r))+
    [Fin.last n].countP (fun z=>decide (z.val<r))=_
  rw [ih,List.countP_cons];by_cases e:n<r <;> simp [e] <;> omega
private theorem count_cart {A B:Type}(xs:List A)(ys:List B)(F:A→Bool)(G:B→Bool):
 (cart xs ys).countP (fun p=>F p.1 && G p.2)=xs.countP F*ys.countP G:=by
 induction xs with
 | nil=>simp [cart]
 | cons x xs ih=>
  rw [cart,List.countP_append,List.countP_map,ih,List.countP_cons]
  cases e:F x <;> simp [Function.comp_def,e,Nat.add_mul,Nat.add_comm]
def grid (W H:Nat):List (Site W H):=cart (List.finRange (W+1)) (List.finRange (H+1))
def rect {W H}(r c:Nat)(s:Site W H):Bool:=decide (s.1.val<r) && decide (s.2.val<c)
def fills {W H}(L:List (Face W H))(R:Site W H→Bool):Prop:=
 (∀s,test L (up s) .x=(R s ^^ R (up s))) ∧ (∀s,test L (right s) .y=(R s ^^ R (right s)))
private theorem comp_count {A:Type}(P:List A)(f:A→Bool):
 P.countP (fun a=> !(f a))=P.length-P.countP f:=by
 have t:=List.length_eq_countP_add_countP (l:=P) f
 have e:P.countP (fun a=>¬f a)=P.countP (fun a=> !(f a)):=by
   apply List.countP_congr;intro x _;cases f x <;> simp
 omega
theorem rectangle_area {W H r c:Nat}(hr:r ≤ W+1)(hc:c ≤ H+1)
 (L:List (Face W H))(flux:fills L (rect r c)):
 min (r*c) ((W+1)*(H+1)-r*c) ≤ L.length:=by
 let S:=grid W H
 have nd:S.Nodup:=nd_cart _ _ (List.nodup_finRange _) (List.nodup_finRange _)
 have B:=budget L S nd
 have len:S.length=(W+1)*(H+1):=by simp [S,grid,length_cart]
 have ar:S.countP (rect r c)=r*c:=by
  change (cart (List.finRange (W+1)) (List.finRange (H+1))).countP (fun z:Site W H=>decide (z.1.val<r) && decide (z.2.val<c))=_
  have E:=count_cart (List.finRange (W+1)) (List.finRange (H+1)) (fun z=>decide (z.val<r)) (fun z=>decide (z.val<c))
  rw [prefix_count,prefix_count,Nat.min_eq_right hr,Nat.min_eq_right hc] at E
  exact E
 rcases sheet_or_complement L (rect r c) flux.1 flux.2 with d|d
 · have E:=funext d;rw [E,ar] at B;omega
 · have E:=funext d;rw [E,comp_count,len,ar] at B;omega

def planeChain {W H}(S:List (Site W H)):List (Face W H):=S.map (fun p=>⟨p,.x,.y⟩)
private theorem planar_cover {W H}(S:List (Site W H))(nd:S.Nodup)(s:Site W H):
 cover (planeChain S) s=decide (s∈S):=by
 induction S with
 | nil=>rfl
 | cons x xs ih=>
  obtain ⟨nf,nn⟩:=List.nodup_cons.mp nd
  change (marked ⟨x,.x,.y⟩ s ^^ cover (planeChain xs) s)=_
  rw [ih nn];by_cases e:x=s
  · subst x;simp [marked,parallel,nf]
  · simp [marked,parallel,e,Ne.symm e]

theorem attainable {W H r c:Nat}(hr:r ≤ W+1)(hc:c ≤ H+1):
 ∃L:List (Face W H),fills L (rect r c) ∧ L.length=min (r*c) ((W+1)*(H+1)-r*c):=by
 let S:=grid W H;let R:Site W H→Bool:=rect r c
 have all(s:Site W H):s∈S:=(mem_cart s.1 s.2 _ _).mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
 have nd:S.Nodup:=nd_cart _ _ (List.nodup_finRange _) (List.nodup_finRange _)
 have len:S.length=(W+1)*(H+1):=by simp [S,grid,length_cart]
 have ar:S.countP R=r*c:=by
   change (cart (List.finRange (W+1)) (List.finRange (H+1))).countP (fun z:Site W H=>decide (z.1.val<r) && decide (z.2.val<c))=_
   have E:=count_cart (List.finRange (W+1)) (List.finRange (H+1)) (fun z=>decide (z.val<r)) (fun z=>decide (z.val<c))
   rw [prefix_count,prefix_count,Nat.min_eq_right hr,Nat.min_eq_right hc] at E
   exact E
 have sel (T:Site W H→Bool)(s:Site W H):
    cover (planeChain (S.filter T)) s=T s:=by
   rw [planar_cover _ (nd.filter _)];simp [all]
 by_cases small:r*c ≤ (W+1)*(H+1)-r*c
 · refine ⟨planeChain (S.filter R),⟨?_,?_⟩,?_⟩
   · intro s;rw [proj_x,sel,sel]
   · intro s;rw [proj_y,sel,sel]
   · rw [Nat.min_eq_left small];simpa [planeChain,←List.countP_eq_length_filter] using ar
 · let T:=fun s=> !(R s)
   have flip(a b:Bool):((!a) ^^ (!b))=(a ^^ b):=by decide +revert
   refine ⟨planeChain (S.filter T),⟨?_,?_⟩,?_⟩
   · intro s;rw [proj_x,sel,sel];exact flip .. 
   · intro s;rw [proj_y,sel,sel];exact flip ..
   · rw [Nat.min_eq_right (by omega)]
     simp [planeChain,←List.countP_eq_length_filter,T,comp_count,len,ar]
#print axioms rectangle_area
#print axioms attainable
end LQG.Continuum.WilsonSurface
