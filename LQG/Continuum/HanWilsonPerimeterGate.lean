import LQG.Continuum.HanWilsonMinimumArea
/-! Wilson couplings are measured on the four *perimeter* sides, not
given the boundary of a hypothetical bulk surface. Compare them with
the actual projected doubled faces at cap 7. Any undersized filling
has a specific projected link whose centre flip detects its sign. -/
namespace LQG.Continuum.WilsonSurface
private theorem edge_of_interval (n:Nat)(p:Fin (n+1))(r:Nat)(hr:r ≤ n+1):
 (decide (p.val<r) ^^ decide ((bump p).val<r))=
 (decide ((bump p).val=0) ^^ decide ((bump p).val=r%(n+1))):=by
 change (decide (p.val<r) ^^ decide ((p.val+1)%(n+1)<r))=
  (decide ((p.val+1)%(n+1)=0) ^^ decide ((p.val+1)%(n+1)=r%(n+1)))
 have hp:=p.isLt
 by_cases rn:r=n+1
 · subst r;have t:((p.val+1)%(n+1))<n+1:=Nat.mod_lt _ (by omega)
   simp [hp,t]
 rw [Nat.mod_eq_of_lt (show r<n+1 by omega)]
 by_cases w:p.val+1=n+1
 · rw [w,Nat.mod_self];have h:¬p.val<r:=by omega
   by_cases z:r=0
   · subst r;simp
   · have p:0<r:=by omega
     simp [h,p,Ne.symm z]
 · rw [Nat.mod_eq_of_lt (show p.val+1<n+1 by omega)]
   by_cases b:p.val+1=r
   · have a:p.val<r:=by omega
     have z:r≠0:=by omega
     simp [a,b,z]
   · by_cases a:p.val<r
     · have g:p.val+1<r:=by omega
       simp [a,g,b]
     · have g:¬p.val+1<r:=by omega
       simp [a,g,b]
def horizontal {W H}(r c:Nat)(link:Site W H):Bool:=
 decide (link.1.val<r) && (decide (link.2.val=0) ^^ decide (link.2.val=c%(H+1)))
def vertical {W H}(r c:Nat)(link:Site W H):Bool:=
 decide (link.2.val<c) && (decide (link.1.val=0) ^^ decide (link.1.val=r%(W+1)))
theorem lower_upper {W H r c}(hc:c ≤ H+1)(s:Site W H):
 horizontal r c (up s)=(rect r c s ^^ rect r c (up s)):=by
 change (decide (s.1.val<r) && (decide ((bump s.2).val=0) ^^ decide ((bump s.2).val=c%(H+1))))=
  ((decide (s.1.val<r) && decide (s.2.val<c)) ^^ (decide (s.1.val<r) && decide ((bump s.2).val<c)))
 rw [←edge_of_interval H s.2 c hc];cases decide (s.1.val<r) <;> simp
theorem right_left {W H r c}(hr:r ≤ W+1)(s:Site W H):
 vertical r c (right s)=(rect r c s ^^ rect r c (right s)):=by
 change (decide (s.2.val<c) && (decide ((bump s.1).val=0) ^^ decide ((bump s.1).val=r%(W+1))))=
  ((decide (s.1.val<r) && decide (s.2.val<c)) ^^ (decide ((bump s.1).val<r) && decide (s.2.val<c)))
 rw [←edge_of_interval W s.1 r hr];cases decide (s.2.val<c) <;> simp
theorem rejecting_link {W H r c}(hr:r ≤ W+1)(hc:c ≤ H+1)
 (S:List (Face W H))(short:S.length<min (r*c) ((W+1)*(H+1)-r*c)):
 (∃v:Site W H,test S v .x≠horizontal r c v) ∨
 (∃v:Site W H,test S v .y≠vertical r c v):=by
 apply Classical.byContradiction;intro h
 have X(v):test S v .x=horizontal r c v:=by
   apply Classical.byContradiction;intro e;exact h (Or.inl ⟨v,e⟩)
 have Y(v):test S v .y=vertical r c v:=by
   apply Classical.byContradiction;intro e;exact h (Or.inr ⟨v,e⟩)
 have bound:=rectangle_area hr hc S
   ⟨fun s=>(X (up s)).trans (lower_upper hc s),fun s=>(Y (right s)).trans (right_left hr s)⟩
 omega

/-- Integral of a monomial after lattice Haar averaging. From a
sign-reversing single-link-column transformation Ward gives zero.
This reduction distinguishes weight order from a claim of nonzero
leading coefficient. Complex- or real-valued coefficients both fit. -/
theorem source_order {R:Type}[Zero R]{W H r c:Nat}(hr:r ≤ W+1)(hc:c ≤ H+1)
 (base degree:Nat)(D:List (Face W H))(deg:degree=base+D.length)
 (coef:R)(xWard:∀v,test D v .x≠horizontal r c v→coef=0)
 (yWard:∀v,test D v .y≠vertical r c v→coef=0)
 (early:degree<base+min (r*c) ((W+1)*(H+1)-r*c)):coef=0:=by
 rcases rejecting_link hr hc D (by omega) with ⟨v,b⟩|⟨v,b⟩
 · exact xWard v b
 · exact yWard v b
#print axioms rejecting_link
#print axioms source_order
end LQG.Continuum.WilsonSurface
