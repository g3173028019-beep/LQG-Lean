import LQG.Continuum.HanFourShapeModulus
import LQG.Continuum.ClockShapeNoncollapse
/-! Positive shape near one configuration propagates to ALL finite larger
or smaller shapes in the interior chart. The statement is about a
pressure-INVARIANT ratio of genuine signed path integrals; it needs
neither an assumed number of light states nor uniform non-cancellation
of the raw integrand. -/
noncomputable section
open Filter Finset Real
open scoped Topology NNReal
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue HanReflect SpectralTail
private theorem one_axis_growth {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀k a b c:ℕ,k≤a→k≤b→k≤c→∀u v n:ℕ,v≤u*(n+1)→
 (shapeRatio k a b c (k+u) m t g h)^(n+1)≤shapeRatio k a b c (k+v) m t g h:=by
 filter_upwards [reference_range ht nt g hp,true_shape_modulus ht nt g hp,eventually_ge_atTop (1:ℕ)] with m range mesh hm
 intro k a b c ka kb kc u v n cover
 have tp:0<t:=lt_of_lt_of_le (by norm_num [lowerT]:0<lowerT) ht.1
 obtain ⟨L,P,H⟩:=actual_modes a b c 0 m hm tp g h (refPressure k m t g h)
 have M(d):shapeRatio k a b c d m t g h=totalPower (d+1) L:=by simpa [shapeRatio,boxClock] using H d
 have cap:totalPower (k+1) L≤1:=by rw [←M k];exact (range k a b c k ka kb kc le_rfl).2
 have A:=ClockShapeGrowth.noncollapse L P (k+1) u n cap
 have B:=((mesh k a b c ka kb kc v (u*(n+1)-v))).1
 have z:k+v+(u*(n+1)-v)=k+u*(n+1):=by omega
 rw [z] at B
 apply le_trans ?_ (sub_nonneg.mp B)
 simp only [M]
 have i:k+1+u=k+u+1:=by omega
 have j:k+1+u*(n+1)=k+u*(n+1)+1:=by omega
 simpa only [i,j] using A

/-- No optimization over powers or transverse volumes. Bounding all
target side offsets by n reference lengths gives an exponent (n+1)^4
independent of L_ref, the regulator, and the starting lengths. -/
theorem propagate_physical_shape {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h):
 ∀ᶠm:ℕ in atTop,∀(k n:ℕ)(u v:Fin 4→ℕ),(∀i,v i≤(k+1)*n)→
 (shapeSample k m t g h u)^((n+1)^4)≤shapeSample k m t g h v:=by
 filter_upwards [one_axis_growth ht nt g hp,reference_range ht nt g hp,eventually_ge_atTop (1:ℕ)] with m H bounds hm
 intro k n u v vb
 let side:=interiorSide k
 let f:=fun a b c d=>shapeRatio k (side a) (side b) (side c) (side d) m t g h
 have tp:0<t:=lt_of_lt_of_le (by norm_num [lowerT]:0<lowerT) ht.1
 have ge(i):k≤side i:=by dsimp [side,interiorSide];omega
 have fp(a b c d):0≤f a b c d:=(bounds k _ _ _ _ (ge a) (ge b) (ge c) (ge d)).1.le
 have cyc(a b c d):f a b c d=f b c d a:=ratio_cycle .. hm tp
 have last(a b c i j:ℕ)(hj:j≤(k+1)*n):(f a b c i)^(n+1)≤f a b c j:=by
   apply H k _ _ _ (ge a) (ge b) (ge c) (k+1+i) (k+1+j) n
   calc k+1+j≤k+1+(k+1)*n:=Nat.add_le_add_left hj _
        _=(k+1)*(n+1):=by rw [Nat.mul_succ];omega
        _≤(k+1+i)*(n+1):=Nat.mul_le_mul_right _ (by omega)
 have first(a b c d i)(ok:i≤(k+1)*n):(f a b c d)^(n+1)≤f i b c d:=by
   rw [cyc a b c d,cyc i b c d];exact last b c d a i ok
 have snd(a b c d i)(ok:i≤(k+1)*n):(f a b c d)^(n+1)≤f a i c d:=by
   rw [cyc a b c d,cyc a i c d];exact first b c d a i ok
 have third(a b c d i)(ok:i≤(k+1)*n):(f a b c d)^(n+1)≤f a b i d:=by
   rw [cyc a b c d,cyc a b i d];exact snd b c d a i ok
 let q:=n+1
 let A:=f (u 0) (u 1) (u 2) (u 3);let B:=f (v 0) (u 1) (u 2) (u 3)
 let C:=f (v 0) (v 1) (u 2) (u 3);let D:=f (v 0) (v 1) (v 2) (u 3)
 let E:=f (v 0) (v 1) (v 2) (v 3)
 have ap:0≤A:=fp ..
 have ab:A^q≤B:=first _ _ _ _ _ (vb 0)
 have bc:B^q≤C:=snd _ _ _ _ _ (vb 1)
 have cd:C^q≤D:=third _ _ _ _ _ (vb 2)
 have de:D^q≤E:=last _ _ _ _ _ (vb 3)
 have a2: (A^q)^q≤C:=(pow_le_pow_left₀ (pow_nonneg ap _) ab _).trans bc
 have a3: ((A^q)^q)^q≤D:=(pow_le_pow_left₀ (by positivity) a2 _).trans cd
 have a4: (((A^q)^q)^q)^q≤E:=(pow_le_pow_left₀ (by positivity) a3 _).trans de
 simp only [←pow_mul] at a4
 change A^(q^4)≤E
 simpa only [show q^4=q*q*q*q by ring] using a4

theorem positive_propagates_to_window {t:ℝ}(ht:t∈band)(nt:eta t≠0)(g:ℝ){h:ℝ≥0}(hp:0<h)
 (k φ:ℕ→ℕ)(grow:Tendsto φ atTop atTop)(u v:ℕ→Fin 4→ℕ)(n:ℕ)
 (cover:∀ᶠs in atTop,∀i,v s i≤(k (φ s)+1)*n)
 (x y:ℝ)(X:Tendsto (fun s=>shapeSample (k (φ s)) (φ s) t g h (u s)) atTop (𝓝 x))
 (Y:Tendsto (fun s=>shapeSample (k (φ s)) (φ s) t g h (v s)) atTop (𝓝 y)):
 x^((n+1)^4)≤y:=by
 apply le_of_tendsto_of_tendsto (X.pow _) Y
 filter_upwards [grow.eventually (propagate_physical_shape ht nt g hp),cover] with s H cover
 exact H _ n _ _ cover
#print axioms propagate_physical_shape
#print axioms positive_propagates_to_window
end LQG.Continuum.HanBulk
