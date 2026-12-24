import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneBottomExactCount
open Function

structure Affine where
  base : ℕ
  slope : ℕ
  deriving DecidableEq

def Affine.eval (u : Affine) (q : ℕ) : ℕ :=
  u.base + u.slope * q

/-- Consume the next low bit, then apply one shortcut step. -/
def Affine.advance (u : Affine) (digit : ℕ) : Affine :=
  let r := u.eval digit
  ⟨shortcutStep r, (if Even r then 1 else 3) * u.slope⟩

theorem advance_eval (u : Affine) (digit q : ℕ) :
    (u.advance digit).eval q = shortcutStep (u.eval (digit + 2 * q)) := by
  have h := shortcutIterate_add_pow 1 (u.eval digit) (u.slope * q)
  simp only [pow_one, iterate_one, shortcutSlope] at h
  unfold Affine.advance Affine.eval at *
  rw [show u.base + u.slope * (digit + 2 * q) =
    u.base + u.slope * digit + 2 * (u.slope * q) by ring, h]
  simp only [Nat.mul_one, mul_assoc]

def lower : Affine := ⟨5093, 59049⟩
def upper : Affine := ⟨137780, 1594323⟩

theorem lower_eval (q : ℕ) :
    lower.eval q = shortcutStep^[7] (9 * (298 + 3456 * q) - 1) := by
  rw [show 9 * (298 + 3456 * q) - 1 = 2681 + 2^7 * (243*q) by omega,
    shortcutIterate_add_pow, show shortcutStep^[7] 2681 = 5093 by decide,
    show shortcutSlope 7 2681 = 243 by decide]
  change 5093 + 59049 * q = _
  omega

theorem upper_eval (q : ℕ) :
    upper.eval q = shortcutStep^[19] (9 * (407764 + 4718592 * q) - 1) := by
  rw [show 9 * (407764 + 4718592 * q) - 1 = 3669875 + 2^19 * (81*q) by omega,
    shortcutIterate_add_pow, show shortcutStep^[19] 3669875 = 137780 by decide,
    show shortcutSlope 19 3669875 = 19683 by decide]
  change 137780 + 1594323 * q = _
  omega

/-- The affine forms at the leaf determined by the low `h` bits of `q`. -/
def leaf : ℕ → Affine → ℕ → Affine
  | 0, u, _ => u
  | h+1, u, q => leaf h (u.advance (q % 2)) (q / 2)

theorem leaf_eval (h : ℕ) (u : Affine) (q : ℕ) :
    (leaf h u q).eval (q / 2^h) = shortcutStep^[h] (u.eval q) := by
  induction h generalizing u q with
  | zero => simp [leaf]
  | succ h ih =>
    rw [leaf, pow_succ', ← Nat.div_div_eq_div_mul, ih, advance_eval,
      Nat.mod_add_div, iterate_succ_apply]

theorem leaf_add_period (h : ℕ) (u : Affine) (r k : ℕ) :
    leaf h u (r + 2^h*k) = leaf h u r := by
  induction h generalizing u r with
  | zero => rfl
  | succ h ih =>
    have hd : (r + 2^(h+1)*k) % 2 = r % 2 := by
      rw [pow_succ', mul_assoc]
      omega
    have hq : (r + 2^(h+1)*k) / 2 = r / 2 + 2^h*k := by
      rw [pow_succ', mul_assoc]
      omega
    rw [leaf, leaf, hd, hq, ih]

theorem leaf_mod_period (h : ℕ) (u : Affine) (q : ℕ) :
    leaf h u (q % 2^h) = leaf h u q := by
  simpa only [Nat.mod_add_div] using (leaf_add_period h u (q % 2^h) (q / 2^h)).symm

def separated (u v : Affine) : Bool :=
  (u.base < v.base && u.slope ≤ v.slope) ||
  (v.base < u.base && v.slope ≤ u.slope)

theorem ne_of_separated {u v : Affine} (h : separated u v = true) (q : ℕ) :
    u.eval q ≠ v.eval q := by
  simp only [separated, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Affine.eval
  rcases h with ⟨hb, hs⟩ | ⟨hb, hs⟩
  · exact (Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right q hs)).ne
  · exact (Nat.add_lt_add_of_lt_of_le hb (Nat.mul_le_mul_right q hs)).ne.symm

/-- Every terminal leaf has identical forms or is strictly separated. -/
def clean : ℕ → Affine → Affine → Bool
  | 0, u, v => decide (u = v) || separated u v
  | h+1, u, v =>
    decide (u = v) ||
      (clean h (u.advance 0) (v.advance 0) && clean h (u.advance 1) (v.advance 1))

theorem leaf_clean (h : ℕ) (u v : Affine) (q : ℕ) (ok : clean h u v = true) :
    leaf h u q = leaf h v q ∨ separated (leaf h u q) (leaf h v q) = true := by
  induction h generalizing u v q with
  | zero => simpa [leaf, clean] using ok
  | succ h ih =>
    simp only [clean, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with rfl | ⟨h0, h1⟩
    · exact Or.inl rfl
    · have d : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases d with d | d
      · simpa only [leaf, d] using ih _ _ (q / 2) h0
      · simpa only [leaf, d] using ih _ _ (q / 2) h1

theorem contact_iff (h q : ℕ) (ok : clean h lower upper = true) :
    shortcutStep^[7+h] (9 * (298 + 3456*q) - 1) =
      shortcutStep^[19+h] (9 * (407764 + 4718592*q) - 1) ↔
      leaf h lower q = leaf h upper q := by
  rw [add_comm 7 h, add_comm 19 h, iterate_add_apply, iterate_add_apply,
    ← lower_eval, ← upper_eval, ← leaf_eval, ← leaf_eval]
  rcases leaf_clean h lower upper q ok with eq | sep
  · simp [eq]
  · constructor
    · exact fun e => (ne_of_separated sep _ e).elim
    · exact fun e => congrArg (fun u => Affine.eval u (q / 2^h)) e

private theorem orbit_label {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    exact ih.trans (inv _)

set_option maxHeartbeats 1200000 in
theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h q : ℕ} (hit : leaf h lower q = leaf h upper q) :
    (P (298 + 3456*q) ↔ P (9 * (298 + 3456*q) - 1)) ↔
      (P (407764 + 4718592*q) ↔ P (9 * (407764 + 4718592*q) - 1)) := by
  have lowerContact :
      shortcutStep^[2] (298 + 3456*q) = shortcutStep^[14] (407764 + 4718592*q) := by
    rw [show 298 + 3456*q = 298 + 2^2 * (864*q) by omega,
      show 407764 + 4718592*q = 407764 + 2^14 * (288*q) by omega,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutStep^[2] 298 = 224 by decide, show shortcutStep^[14] 407764 = 224 by decide,
      show shortcutSlope 2 298 = 3 by decide, show shortcutSlope 14 407764 = 9 by decide]
    omega
  have upperContact :
      shortcutStep^[7+h] (9 * (298 + 3456*q) - 1) =
      shortcutStep^[19+h] (9 * (407764 + 4718592*q) - 1) := by
    rw [add_comm 7 h, add_comm 19 h, iterate_add_apply, iterate_add_apply,
      ← lower_eval, ← upper_eval, ← leaf_eval, ← leaf_eval, hit]
  have lo := orbit_label inv 2 (298 + 3456*q)
  rw [lowerContact] at lo
  have low := lo.trans (orbit_label inv 14 (407764 + 4718592*q)).symm
  have hi := orbit_label inv (7+h) (9 * (298 + 3456*q) - 1)
  rw [upperContact] at hi
  have high := hi.trans (orbit_label inv (19+h) (9 * (407764 + 4718592*q) - 1)).symm
  exact ⟨fun p => low.symm.trans (p.trans high), fun p => low.trans (p.trans high.symm)⟩

/-- Number of occupied residues after expansion to the horizon modulus. -/
def count : ℕ → Affine → Affine → ℕ
  | 0, u, v => if u = v then 1 else 0
  | h+1, u, v => if u = v then 2^(h+1) else
    count h (u.advance 0) (v.advance 0) + count h (u.advance 1) (v.advance 1)

private theorem sum_range_binary (f : ℕ → ℕ) (n : ℕ) :
    ∑ q ∈ Finset.range (2*n), f q =
      (∑ q ∈ Finset.range n, f (2*q)) + (∑ q ∈ Finset.range n, f (2*q+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

theorem count_eq_card (h : ℕ) (u v : Affine) :
    count h u v = ((Finset.range (2^h)).filter fun q => leaf h u q = leaf h v q).card := by
  simp only [Finset.card_filter]
  induction h generalizing u v with
  | zero => by_cases eq : u = v <;> simp [count, leaf, eq]
  | succ h ih =>
    by_cases eq : u = v
    · subst v
      simp [count]
    · rw [count, ite_eq_right eq, pow_succ', sum_range_binary, ih, ih]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro q _
      · rw [leaf, leaf, show (2*q)%2=0 by omega, show (2*q)/2=q by omega]
      · rw [leaf, leaf, show (2*q+1)%2=1 by omega, show (2*q+1)/2=q by omega]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem clean24 : clean 17 lower upper = true := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem count24 : count 17 lower upper = 3223 := by
  decide +kernel

/-- Count pruned leaves, recording one class at its first affine contact. -/
def classCount : ℕ → Affine → Affine → ℕ
  | 0, u, v => if u = v then 1 else 0
  | h+1, u, v => if u = v then 1 else
    classCount h (u.advance 0) (v.advance 0) + classCount h (u.advance 1) (v.advance 1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem classes24 : classCount 17 lower upper = 843 := by
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 40000000 in
theorem census21 : count 14 lower upper = 240 ∧ classCount 14 lower upper = 88 := by
  decide +kernel

theorem bounded_contact24 (q : ℕ) :
    (∃ j ≤ 24, shortcutStep^[j] (9 * (298 + 3456*q) - 1) =
      shortcutStep^[12+j] (9 * (407764 + 4718592*q) - 1)) ↔
    leaf 17 lower (q % 2^17) = leaf 17 upper (q % 2^17) := by
  rw [leaf_mod_period, leaf_mod_period, ← contact_iff 17 q clean24]
  change (∃ j ≤ 24, shortcutStep^[j] _ = shortcutStep^[12+j] _) ↔
    shortcutStep^[24] _ = shortcutStep^[36] _
  constructor
  · rintro ⟨j, hj, e⟩
    rw [show 24 = (24-j)+j by omega, show 36 = (24-j)+(12+j) by omega,
      iterate_add_apply, iterate_add_apply, e]
  · exact fun e => ⟨24, le_rfl, e⟩

theorem bounded_contact24_count :
    ((Finset.range (2^17)).filter fun q =>
      leaf 17 lower q = leaf 17 upper q).card = 3223 := by
  rw [← count_eq_card, count24]

theorem bounded_contact24_miss_count :
    (Finset.range (2^17) \ ((Finset.range (2^17)).filter fun q =>
      leaf 17 lower q = leaf 17 upper q)).card = 127849 := by
  have sub := Finset.filter_subset (fun q => leaf 17 lower q = leaf 17 upper q)
    (Finset.range (2^17))
  have add := Finset.card_sdiff_add_card_eq_card sub
  rw [bounded_contact24_count, Finset.card_range] at add
  exact Nat.eq_sub_of_add_eq add

#print axioms bounded_contact24
#print axioms bounded_contact24_count
#print axioms bounded_contact24_miss_count
#print axioms transport
#print axioms census21
#print axioms classes24

end CollatzConjecture.OneBottomExactCount
