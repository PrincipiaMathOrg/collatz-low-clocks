import Collatz.Community.Ledger.ParityCylinder
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! A parity word separates the actual row parameters that fall in one
dyadic parent band. The odd factor of the source stride is retained. -/
namespace CollatzConjecture.RegistryRowWordInjection
open TriplingOneFamilySparseRequests ParityCylinder

def InBand (r : RequestRay) (L t : ℕ) := 2^L ≤ parent r t ∧ parent r t < 2^(L+1)

private theorem spaced_impossible {r : RequestRay} {L t u d : ℕ}
    (ht : InBand r L t) (hu : InBand r L u)
    (width : 2^L ≤ r.parentStride*d) (gap : t+d ≤ u) : False := by
  have dist := Nat.mul_le_mul_left r.parentStride gap
  rw [Nat.mul_add] at dist
  obtain ⟨low,_⟩ := ht
  obtain ⟨_,high⟩ := hu
  unfold parent at low high
  rw [pow_succ] at high
  omega

theorem parameters_equal_of_modEq {r : RequestRay} {L t u d : ℕ}
    (ht : InBand r L t) (hu : InBand r L u)
    (width : 2^L ≤ r.parentStride*d) (eq : t ≡ u [MOD d]) : t=u := by
  have no {v w} (a : InBand r L v) (b : InBand r L w) (lt : v<w) (mod : v ≡ w [MOD d]) : False := by
    have dvd := (Nat.modEq_iff_dvd' lt.le).mp mod
    have large := Nat.le_of_dvd (by omega : 0<w-v) dvd
    exact spaced_impossible a b width (by omega)
  rcases lt_trichotomy t u with lt|e|gt
  · exact False.elim (no ht hu lt eq)
  · exact e
  · exact False.elim (no hu ht gt eq.symm)

/-- If the entire dyadic parent band fits inside one stride, there is at
most one eligible row parameter. -/
theorem small_band {r : RequestRay} {L t u : ℕ} (ht : InBand r L t)
    (hu : InBand r L u) (stride : 2^L ≤ r.parentStride) : t=u :=
  parameters_equal_of_modEq ht hu (by simpa using stride : 2^L ≤ r.parentStride*1) (by change t%1=u%1; omega)

/-- The full length is a+q, where a is the dyadic depth of the source
stride and q=L-b in a band above the parent stride depth b. -/
theorem mixed_injective {r : RequestRay} {L a q u : ℕ}
    (factor : r.sourceStride=2^a*u) (unit : Nat.Coprime u 2)
    (width : 2^L ≤ r.parentStride*2^q) :
    Set.InjOn (fun t=>parityCode (a+q) (source r t)) {t | InBand r L t} := by
  intro t ht v hv same
  let k := a+q
  obtain ⟨z,hz⟩ := parityCode_residue_surjective k (parityCode k (source r t))
  have h1 := (parityCode_eq_iff_mod_eq k _ z hz (source r t)).mp rfl
  have h2 := (parityCode_eq_iff_mod_eq k _ z hz (source r v)).mp same.symm
  have mod : source r t ≡ source r v [MOD 2^(a+q)] := h1.trans h2.symm
  change r.sourceBase+r.sourceStride*t ≡ r.sourceBase+r.sourceStride*v [MOD 2^(a+q)] at mod
  have cut := Nat.ModEq.add_left_cancel' r.sourceBase mod
  rw [factor,pow_add,mul_assoc,mul_assoc] at cut
  have reduced := Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^a ≠ 0) cut
  exact parameters_equal_of_modEq ht hv width (Nat.ModEq.cancel_left_of_coprime (unit.pow_right q).symm reduced)

theorem band_width {r : RequestRay} {b q : ℕ} (stride : 2^b ≤ r.parentStride) :
    2^(b+q) ≤ r.parentStride*2^q := by
  rw [pow_add]
  exact Nat.mul_le_mul_right _ stride

/-- The registry's cross-multiplied size inequalities put all a+q
actual parity inputs inside the original Nat.size horizon. -/
theorem within_size {r : RequestRay} {a b q t : ℕ}
    (base : 2^a*r.parentBase ≤ 2^b*r.sourceBase)
    (stride : 2^a*r.parentStride ≤ 2^b*r.sourceStride)
    (ht : InBand r (b+q) t) : a+q ≤ Nat.size (source r t) := by
  have shape : 2^a*parent r t ≤ 2^b*source r t := by
    unfold parent source
    have ht' := Nat.mul_le_mul_right t stride
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_le_add base ht'
  have p := (Nat.mul_le_mul_left (2^a) ht.1).trans shape
  rw [pow_add] at p
  have exchange : 2^a*(2^b*2^q)=2^b*2^(a+q) := by rw [pow_add];ring
  rw [exchange] at p
  have lower := Nat.le_of_mul_le_mul_left p (by positivity : 0<(2:ℕ)^b)
  by_contra! small
  have upper := Nat.size_le.mp small.le
  omega

theorem fixed_prefix {r : RequestRay} {a u : ℕ} (factor : r.sourceStride=2^a*u) (t : ℕ) :
    parityCode a (source r t)=parityCode a r.sourceBase := by
  unfold source
  rw [factor,mul_assoc]
  exact parityCode_add_pow .. 

/-- Count actual eligible parameters against any proven word predicate. -/
theorem card_le_words {r : RequestRay} {L a q u : ℕ}
    (factor : r.sourceStride=2^a*u) (unit : Nat.Coprime u 2)
    (width : 2^L ≤ r.parentStride*2^q)
    (ts : Finset ℕ) (words : Finset (Fin (a+q) → Fin 2))
    (band : ∀ t∈ts, InBand r L t)
    (pass : ∀ t∈ts, parityCode (a+q) (source r t) ∈ words) :
    ts.card ≤ words.card := by
  classical
  let f := fun t=>parityCode (a+q) (source r t)
  have inj : Set.InjOn f (ts : Set ℕ) := by
    intro t ht v hv h
    exact mixed_injective factor unit width (band t ht) (band v hv) h
  have sub : ts.image f ⊆ words := by
    rintro _ mem
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp mem
    exact pass t ht
  simpa only [Finset.card_image_of_injOn inj] using Finset.card_le_card sub

end CollatzConjecture.RegistryRowWordInjection
