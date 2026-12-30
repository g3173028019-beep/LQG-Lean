import LQG.Continuum.HanCasimirShellParity
/-! Reify the actual occupation array (one multiplicity for each
allowed doubled spin). The same list simultaneously accounts for
particle number, compact-link charge and Casimir energy. Quantization
also excludes the first four energies above the all-fundamental cost,
which sharpens the odd-shell exclusion for large fugacity degree. -/
namespace LQG.Continuum.HanCasimirArea
open HanStaggered (par)
open WilsonSurface
abbrev Rows:=List (Nat×Nat) -- (twice-spin minus one, multiplicity)
def strands:Rows→List Nat|[]=>[]|p::ps=>List.replicate p.2 p.1++strands ps
def moment (f:Nat→Nat):Rows→Nat|[]=>0|p::ps=>p.2*f p.1+moment f ps
def measure (f:Nat→Nat):List Nat→Nat|[]=>0|n::l=>f n+measure f l
private theorem m_append (f:Nat→Nat)(a b:List Nat):measure f (a++b)=measure f a+measure f b:=by
 induction a with
 | nil=>simp [measure]
 | cons x a ih=>simp [measure,ih,Nat.add_assoc]
private theorem m_rep (f:Nat→Nat)(n k:Nat):measure f (List.replicate k n)=k*f n:=by
 induction k with
 | zero=>simp [measure]
 | succ k ih=>simp [List.replicate_succ,measure,ih,Nat.succ_mul,Nat.add_comm]
theorem accounting (f:Nat→Nat)(r:Rows):measure f (strands r)=moment f r:=by
 induction r with
 | nil=>rfl
 | cons p ps ih=>rw [strands,m_append,m_rep,ih,moment]
private theorem interpretations (l:List Nat):measure cas l=enTail l ∧
 measure (fun i=>i+1) l=spinSum l ∧ measure (fun _=>1) l=l.length:=by
 induction l with
 | nil=>exact ⟨rfl,rfl,rfl⟩
 | cons n l ih=>simp [measure,enTail,spinSum,ih.1,ih.2.1,ih.2.2,Nat.add_comm]
def unpack (r:Rows):Stack:=match strands r with|[]=>base|n::l=>⟨n,l⟩
theorem actual_rows (r:Rows)(live:0<moment cas r):
 energy (unpack r)=moment cas r ∧
 extra (unpack r)+1=moment (fun _=>1) r ∧
 phase (unpack r)=par (moment (fun i=>i+1) r):=by
 have E:=accounting cas r;have N:=accounting (fun _=>1) r;have S:=accounting (fun i=>i+1) r
 have I:=interpretations (strands r)
 cases e:strands r with
 | nil=>rw [e] at E;change 0=_ at E;omega
 | cons a l=>
   rw [e] at E S N I;dsimp only [enTail,spinSum,List.length_cons] at I
   simp only [unpack,e,energy,phase,extra];exact ⟨I.1.symm.trans E,I.2.2.symm.trans N,congrArg par (I.2.1.symm.trans S)⟩
/-- Work on a complete physical list of faces. First use the same
column of real compact links as in the source term. Then remove the
uniform background only if its six-valent parity has truly vanished. -/
theorem actual_flux_list {P:Type}{W H:Nat}(L:List P)(proj:P→Face W H)(arr:P→Rows)
 (v:Site W H)(d:Dir)(h:P→Nat)(boundary_charge:∀p,par (h p)=boundary (proj p) v d)
 (live:∀p,0<moment cas (arr p)):
 let F:=L.map (fun p=>(⟨proj p,unpack (arr p)⟩:Cell W H))
 par ((L.map (fun p=>moment (fun k=>k+1) (arr p)*h p)).sum)=
   (test (L.map proj) v d ^^ test (charged F) v d):=by
 let pack:=fun p=>(⟨proj p,unpack (arr p)⟩:Cell W H)
 have Q:par ((L.map (fun p=>moment (fun k=>k+1) (arr p)*h p)).sum)=fluxWord (L.map pack) v d:=by
   induction L with
   | nil=>rfl
   | cons x l ih=>
     simp only [List.map_cons,List.sum_cons,par_add,HanStaggered.product_parity,fluxWord,pack]
     rw [boundary_charge,(actual_rows _ (live x)).2.2,ih]
 rw [Q,exact_flux];simp only [List.map_map,pack,Function.comp_def]
private theorem base_gap (k:Nat):cas k=3 ∨ 8≤cas k:=by
 cases k with
 | zero=>exact Or.inl rfl
 | succ i=>exact Or.inr (Nat.mul_le_mul (show 2≤i+1+1 by omega) (show 4≤i+1+3 by omega))
private theorem tail_gap (l:List Nat):enTail l=3*l.length ∨ 3*l.length+5≤enTail l:=by
 induction l with
 | nil=>exact Or.inl rfl
 | cons x t ih=>have E:=base_gap x;simp only [enTail,List.length_cons];omega
theorem particle_gap (s:Stack):energy s=3*(extra s+1) ∨ 3*(extra s+1)+5≤energy s:=by
 rcases s with ⟨x,l⟩;have E:=base_gap x;have T:=tail_gap l;dsimp [extra,energy];omega
theorem field_gap {W H}(L:List (Cell W H)):
 cost L=3*population L ∨ 3*population L+5≤cost L:=by
 induction L with
 | nil=>exact Or.inl rfl
 | cons x l ih=>have G:=particle_gap x.stack;simp only [cost,excess,population];omega
theorem phase_improves_cost {W H}(L:List (Cell W H))(q:Bool)
 (shell:par (cost L)=q)(mismatch:par (population L)≠q):
 3*population L+5≤cost L:=by
 rcases field_gap L with all|got
 · rw [all,HanStaggered.product_parity] at shell
   have three:par 3=true:=by decide
   rw [three,Bool.true_and] at shell;exact (mismatch shell).elim
 · exact got
#print axioms actual_rows
#print axioms actual_flux_list
#print axioms field_gap
#print axioms phase_improves_cost
end LQG.Continuum.HanCasimirArea
