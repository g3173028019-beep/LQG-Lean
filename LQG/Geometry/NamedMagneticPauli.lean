import LQG.Geometry.MarkedMagneticRead
/-! Physical Pauli insertions with arbitrarily many named constituent
sites. The lifted matrix acts directly on magnetic configurations with
arbitrary entangled spectators, not on a precomputed effective symbol. -/
namespace LQG.Geometry.NamedMagneticPauli
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations LQG.Geometry.LabeledPauliEdges
open LQG.Geometry.CoherentMatchingTensor LQG.Geometry.LabeledMagneticFunctional
open LQG.Geometry.MarkedMagneticRead
variable {R A:Type} [CommRing R] [DecidableEq A]

def put (s:Config A) (a:A) (b:Bool) : Config A := fun j=>if j=a then b else s j
def one (i:R) (a:A) (k:Axis) (f:Wf A R) : Wf A R := fun s=>
  pauli i k (fun b=>f (put s a b)) (s a)
def rotate (i:R) (a:A) (k:Axis) (z:A→Spinor R) : A→Spinor R :=
  fun j=>if j=a then pauli i k (z a) else z j

theorem pauli_lin (i:R) (k:Axis) (c d:R) (f h:Spinor R) (b:Bool) :
    pauli i k (fun x=>c*f x+d*h x) b=c*pauli i k f b+d*pauli i k h b := by
  cases k <;> cases b <;> simp [pauli] <;> grind
theorem one_lin (i:R) (a:A) (k:Axis) (c d:R) (f h:Wf A R) :
    one i a k (fun s=>c*f s+d*h s)=fun s=>c*one i a k f s+d*one i a k h s := by
  funext s;exact pauli_lin _ _ _ _ _ _ _
theorem pauli_scale (i:R) (k:Axis) (f:Spinor R) (d:R) (b:Bool) :
    pauli i k (fun x=>f x*d) b=pauli i k f b*d := by
  cases k <;> cases b <;> simp [pauli] <;> grind

theorem actual_site (i:R) (g:List A) (hd:g.Nodup) (a:A) (ha:a∈g) (k:Axis) (z:A→Spinor R) :
    one i a k (waveOn g z)=waveOn g (rotate i a k z) := by
  funext s
  have H:=List.perm_cons_erase ha
  have hn:¬a∈g.erase a:=(List.nodup_cons.mp (H.nodup_iff.mp hd)).1
  have harg:(fun b=>waveOn g z (put s a b))=fun b=>z a b*waveOn (g.erase a) z s := by
    funext b;rw [wave_perm H];simp only [waveOn]
    have he:=wave_congr (g.erase a) z (put s a b) s
      (fun k hk=>by simp [put,show k≠a from fun e=>hn (e▸hk)])
    simp [put,he]
  have hz:waveOn (g.erase a) (rotate i a k z) s=waveOn (g.erase a) z s := by
    apply wave_agrees;intro j hj;simp [rotate,show j≠a from fun e=>hn (e▸hj)]
  change pauli i k _ _=_
  rw [harg,pauli_scale,wave_perm H];simp [waveOn,rotate,hz]

/-- Local chart bridge for a named slot; arbitrary fixed spectators are
left untouched. It will identify invariant pairs and triples with genuine
permutations even when two different graspings share one or more legs. -/
theorem put_first {a b c:A} (s:Config A) (x y z u:Bool) :
    put (chart s a b c (x,y,z)) a u=chart s a b c (u,y,z) := by
  funext j;unfold put chart;by_cases h:j=a <;> simp [h]
theorem put_second {a b c:A} (hab:a≠b) (s:Config A) (x y z u:Bool) :
    put (chart s a b c (x,y,z)) b u=chart s a b c (x,u,z) := by
  funext j;unfold put chart;by_cases ha:j=a <;> by_cases hb:j=b <;> simp_all
theorem put_third {a b c:A} (hac:a≠c) (hbc:b≠c) (s:Config A) (x y z u:Bool) :
    put (chart s a b c (x,y,z)) c u=chart s a b c (x,y,u) := by
  funext j;unfold put chart;by_cases ha:j=a <;> by_cases hb:j=b <;> by_cases hc:j=c <;> simp_all

theorem act_first (i:R) {a b c:A} (s:Config A) (k:Axis) (f:Wf A R) (p:B3) :
    one i a k f (chart s a b c p)=act1 i k (fun w=>f (chart s a b c w)) p := by
  rcases p with ⟨x,y,z⟩;simp only [one,act1,put_first];simp [chart]
theorem act_second (i:R) {a b c:A} (hab:a≠b) (s:Config A) (k:Axis) (f:Wf A R) (p:B3) :
    one i b k f (chart s a b c p)=act2 i k (fun w=>f (chart s a b c w)) p := by
  rcases p with ⟨x,y,z⟩;simp only [one,act2,put_second hab];simp [chart,Ne.symm hab]
theorem act_third (i:R) {a b c:A} (hac:a≠c) (hbc:b≠c) (s:Config A) (k:Axis) (f:Wf A R) (p:B3) :
    one i c k f (chart s a b c p)=act3 i k (fun w=>f (chart s a b c w)) p := by
  rcases p with ⟨x,y,z⟩;simp only [one,act3,put_third hac hbc];simp [chart,Ne.symm hac,Ne.symm hbc]

#print axioms actual_site
end LQG.Geometry.NamedMagneticPauli
