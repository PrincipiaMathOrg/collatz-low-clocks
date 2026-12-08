import Collatz.Ledger.TriplingRevisedRank

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000

private theorem shallowLong_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a x : ℕ} (h : shortcutStep^[n] a = x) : P a ↔ P x := by
  subst x
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem shallowLong_Q_sub (n a : ℕ) : 9 * (n - a) - 1 = 9 * n - (9 * a + 1) := by
  omega

private theorem shallowLong_scaled {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (l a j h u t f m : ℕ) (hu : 0 < u) (ht : 0 < t)
    (hf : f = 2 ^ l * t) (hm : m = 3 ^ j * t) (ha : a ≤ 2 ^ l)
    (hstep : shortcutStep^[l] (2 ^ l - a) = 3 ^ j - 1)
    (hslope : shortcutSlope l (2 ^ l - a) = 3 ^ j) :
    P (f * (2 ^ h * u) - a) ↔ P (m * (3 ^ h * u) - 1) := by
  let v := 2 ^ h * (t * u)
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have hstart : f * (2 ^ h * u) - a = (2 ^ l - a) + 2 ^ l * k := by
    rw [hf, show (2 : ℕ) ^ l * t * (2 ^ h * u) = 2 ^ l * v by dsimp [v]; ac_rfl,
      hk, Nat.mul_succ]
    omega
  have hopen : shortcutStep^[l] (f * (2 ^ h * u) - a) = 2 ^ h * (3 ^ j * (t * u)) - 1 := by
    rw [hstart, shortcutIterate_add_pow, hstep, hslope,
      show 2 ^ h * (3 ^ j * (t * u)) = (3 : ℕ) ^ j * v by dsimp [v]; ac_rfl,
      hk, Nat.mul_succ]
    have hs : 0 < (3 : ℕ) ^ j := by positivity
    omega
  have hend := adaptive_odd_shift h (3 ^ j * (t * u)) (by positivity)
  have hfinish : (3 : ℕ) ^ h * (3 ^ j * (t * u)) = m * (3 ^ h * u) := by rw [hm]; ac_rfl
  rw [hfinish] at hend
  exact (shallowLong_label hp hopen).trans (shallowLong_label hp hend)

private theorem shallowLong_edge {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (l a r s h u f i j : ℕ) (hu : 0 < u) (hf : f = 2 ^ l * 27)
    (hi : 3 ^ i = 3 ^ r * 27) (hj : 3 ^ j = 3 ^ s * 243) (ha : 9 * a + 1 ≤ 2 ^ l)
    (hstep : shortcutStep^[l] (2 ^ l - a) = 3 ^ r - 1)
    (hstepQ : shortcutStep^[l] (2 ^ l - (9 * a + 1)) = 3 ^ s - 1)
    (hslope : shortcutSlope l (2 ^ l - a) = 3 ^ r)
    (hslopeQ : shortcutSlope l (2 ^ l - (9 * a + 1)) = 3 ^ s)
    (hcmp : P (f * (2 ^ h * u) - a) ↔ P (9 * (f * (2 ^ h * u) - a) - 1)) :
    P (3 ^ i * (3 ^ h * u) - 1) ↔ P (3 ^ j * (3 ^ h * u) - 1) := by
  have hl := shallowLong_scaled hp l a r h u 27 f (3 ^ i) hu (by decide) hf hi (by omega) hstep hslope
  have hr : P (9 * (f * (2 ^ h * u) - a) - 1) ↔ P (3 ^ j * (3 ^ h * u) - 1) := by
    rw [shallowLong_Q_sub, ← Nat.mul_assoc 9 f (2 ^ h * u)]
    exact shallowLong_scaled hp l (9 * a + 1) s h u 243 (9 * f) (3 ^ j) hu (by decide)
      (by rw [hf]; ring) hj ha hstepQ hslopeQ
  exact hl.symm.trans (hcmp.trans hr)

private theorem shallowLong_avoid {n d m r : ℕ} (hd : d ∣ m)
    (hne : n % d ≠ r % d) : n % m ≠ r := by
  intro h
  apply hne
  rw [← Nat.mod_mod_of_dvd n hd, h]

private theorem shallowLong_helperWeight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (hb : n % 512 = 8 ∨ n % 512 = 213) (ht : n % 81 = 37 ∨ n % 81 = 28) : W n ≤ n := by
  have bin {m r : ℕ} (hd : 512 ∣ m) (h8 : r % 512 ≠ 8) (h213 : r % 512 ≠ 213) : n % m ≠ r := by
    apply shallowLong_avoid hd
    rcases hb with h | h
    · rw [h]; exact Ne.symm h8
    · rw [h]; exact Ne.symm h213
  have ter {r : ℕ} (h37 : r % 81 ≠ 37) (h28 : r % 81 ≠ 28) : n % 4782969 ≠ r := by
    apply shallowLong_avoid (d := 81) (by decide)
    rcases ht with h | h
    · rw [h]; exact Ne.symm h37
    · rw [h]; exact Ne.symm h28
  have h0 : n % 1099511627776 ≠ 0 := bin (by decide) (by decide) (by decide)
  have h1 : n % 1099511627776 ≠ 1099511627775 := bin (by decide) (by decide) (by decide)
  have h8 : n % 1099511627776 ≠ 1099511627768 := bin (by decide) (by decide) (by decide)
  have h17 : n % 1099511627776 ≠ 1099511627759 := bin (by decide) (by decide) (by decide)
  have h8192 : n % 8192 ≠ 2031 := bin (by decide) (by decide) (by decide)
  have h262144 : n % 262144 ≠ 194543 := bin (by decide) (by decide) (by decide)
  have h16 : n % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd n (show 16 ∣ 512 by decide)]
    rcases hb with h | h <;> rw [h] <;> decide
  have hf : n % 4 ≠ 1 ∨ (3 * n + 1) % 512 = 128 := by
    rcases hb with h | h
    · left
      rw [← Nat.mod_mod_of_dvd n (show 4 ∣ 512 by decide), h]
      decide
    · exact Or.inr (by omega)
  have hp : n % 4782969 ≠ 1 := ter (by decide) (by decide)
  have hm : n % 4782969 ≠ 4782952 := ter (by decide) (by decide)
  apply hw.2.2 n _ hf h262144
  simp [extendedTriplingWeight, h8192, h16, hp, hm, h17, h8, h1, h0]

private theorem shallowLong_residues {n a : ℕ} (ha : a = 1016 ∨ a = 1835)
    (hbin : (n + a) % 512 = 0) (hter : (n + a) % 81 = 0) :
    (n % 512 = 8 ∨ n % 512 = 213) ∧ (n % 81 = 37 ∨ n % 81 = 28) := by
  rcases ha with rfl | rfl
  · exact ⟨Or.inl (by omega), Or.inl (by omega)⟩
  · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

private theorem shallowLong_cap (k : ℕ) : 884736 * (42 + 81 * k) < 1048576 * (73 + 144 * k) := by
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 884736 81 k, ← Nat.mul_assoc 1048576 144 k]
  exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right k (by decide))

private theorem shallowLong_paid {P : ℕ → Prop} {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (k f a : ℕ) (hflo : 1728 ≤ f) (hfhi : f ≤ 884736) (hf27 : 27 ∣ f)
    (ha : a = 1016 ∨ a = 1835) (hc : 512 ∣ 42 + 81 * k)
    (hprice : 1048576 * (73 + 144 * k) ≤ W (73 + 144 * k))
    (hbelow : TriplingAgreementBelowWith W P (73 + 144 * k)) :
    P (f * (42 + 81 * k) - a) ↔ P (9 * (f * (42 + 81 * k) - a) - 1) := by
  let c := 42 + 81 * k
  let n := f * c - a
  have ha' : a ≤ 1835 := by rcases ha with rfl | rfl <;> decide
  have hc42 : 42 ≤ c := Nat.le_add_right _ _
  have hmin : 1835 < f * c := calc
    _ < 1728 * 42 := by decide
    _ ≤ f * 42 := Nat.mul_le_mul_right _ hflo
    _ ≤ _ := Nat.mul_le_mul_left _ hc42
  have hac := ha'.trans_lt hmin
  have hn : 0 < n := Nat.sub_pos_of_lt hac
  have hsum : n + a = f * c := Nat.sub_add_cancel hac.le
  have hbin : (n + a) % 512 = 0 := by
    rw [hsum]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hc f)
  have hter : (n + a) % 81 = 0 := by
    obtain ⟨q, hq⟩ := hf27
    rw [hsum, hq]
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨q * (14 + 27 * k), ?_⟩
    dsimp only [c]
    ring
  obtain ⟨hb, ht⟩ := shallowLong_residues ha hbin hter
  have hn9 : n % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (show 9 ∣ 81 by decide)]
    rcases ht with h | h <;> rw [h]
  have hsize : n < 1048576 * (73 + 144 * k) := calc
    _ ≤ f * c := Nat.sub_le _ _
    _ ≤ 884736 * c := Nat.mul_le_mul_right _ hfhi
    _ < _ := shallowLong_cap k
  exact hbelow n hn hn9 (lt_of_le_of_lt (shallowLong_helperWeight hw hb ht) (hsize.trans_le hprice))

private theorem shallowLong_powScaled (p h l u : ℕ) : p ^ (h + l) * u = p ^ l * (p ^ h * u) :=
  (congrArg (· * u) (pow_add p h l)).trans
    ((Nat.mul_assoc _ _ _).trans (Nat.mul_left_comm _ _ _))

private theorem shallowLong_index (h u : ℕ) :
    (3 : ℕ) ^ (h + 37) * (3 * u) = 3 ^ 38 * (3 ^ h * u) := by
  calc
    _ = 3 * (3 ^ (h + 37) * u) := (Nat.mul_left_comm _ _ _).symm
    _ = 3 * (3 ^ 37 * (3 ^ h * u)) := congrArg (3 * ·) (shallowLong_powScaled 3 h 37 u)
    _ = (3 * 3 ^ 37) * (3 ^ h * u) := (Nat.mul_assoc _ _ _).symm
    _ = _ := congrArg (· * (3 ^ h * u)) (by decide)

private theorem shallowLong_labelEq {P : ℕ → Prop} {a b : ℕ} (h : a = b) :
    P (a - 1) ↔ P (b - 1) := by
  subst b
  exact Iff.rfl

set_option maxHeartbeats 4000000 in
/-- The normalized pair at the shallow blocked phase agrees when the secondary
return has at least thirty-seven powers of two and the target has the full budget. -/
theorem triplingAgreement_of_shallowLongReturn {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {k h u : ℕ}
    (hshape : 42 + 81 * k = 2 ^ (h + 37) * u) (hu : Odd u)
    (hprice : 1048576 * (73 + 144 * k) ≤ W (73 + 144 * k))
    (hbelow : TriplingAgreementBelowWith W P (73 + 144 * k)) :
    P (3 ^ (h + 37) * u - 1) ↔ P (3 ^ (h + 37) * (3 * u) - 1) := by
  have hcv : 42 + 81 * k = 137438953472 * (2 ^ h * u) := hshape.trans
    ((shallowLong_powScaled 2 h 37 u).trans (congrArg (· * (2 ^ h * u)) (by decide)))
  have hC512 : 512 ∣ 42 + 81 * k := by
    rw [hcv]
    exact (by decide : (512 : ℕ) ∣ 137438953472).trans (dvd_mul_right _ _)
  have paid (f a : ℕ) (hflo : 1728 ≤ f) (hfhi : f ≤ 884736) (hf27 : 27 ∣ f)
      (ha : a = 1016 ∨ a = 1835) :
      P ((f * 137438953472) * (2 ^ h * u) - a) ↔
      P (9 * ((f * 137438953472) * (2 ^ h * u) - a) - 1) := by
    have he := shallowLong_paid hw k f a hflo hfhi hf27 ha hC512 hprice hbelow
    have hf : f * (42 + 81 * k) = (f * 137438953472) * (2 ^ h * u) :=
      (congrArg (f * ·) hcv).trans (Nat.mul_assoc _ _ _).symm
    rw [hf] at he
    exact he
  have h37_27 := shallowLong_edge hp 48 1016 34 22 h u (55296 * 137438953472) 37 27
    hu.pos (by decide) (by decide) (by decide) (by decide)
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (paid 55296 1016 (by decide) (by decide) (by decide) (Or.inl rfl))
  have h34_27 := shallowLong_edge hp 43 1835 31 22 h u (1728 * 137438953472) 34 27
    hu.pos (by decide) (by decide) (by decide) (by decide)
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (paid 1728 1835 (by decide) (by decide) (by decide) (Or.inr rfl))
  have h41_34 := shallowLong_edge hp 50 1835 38 29 h u (221184 * 137438953472) 41 34
    hu.pos (by decide) (by decide) (by decide) (by decide)
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (paid 221184 1835 (by decide) (by decide) (by decide) (Or.inr rfl))
  have h41_31 := shallowLong_edge hp 52 1016 38 26 h u (884736 * 137438953472) 41 31
    hu.pos (by decide) (by decide) (by decide) (by decide)
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (paid 884736 1016 (by decide) (by decide) (by decide) (Or.inl rfl))
  have h38_31 := shallowLong_edge hp 47 1835 35 26 h u (27648 * 137438953472) 38 31
    hu.pos (by decide) (by decide) (by decide) (by decide)
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [iterate_succ_apply', shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (by norm_num [shortcutSlope, shortcutStep, Nat.even_iff])
    (paid 27648 1835 (by decide) (by decide) (by decide) (Or.inr rfl))
  calc
    P (3 ^ (h + 37) * u - 1) ↔ P (3 ^ 37 * (3 ^ h * u) - 1) :=
      shallowLong_labelEq (shallowLong_powScaled 3 h 37 u)
    _ ↔ P (3 ^ 27 * (3 ^ h * u) - 1) := h37_27
    _ ↔ P (3 ^ 34 * (3 ^ h * u) - 1) := h34_27.symm
    _ ↔ P (3 ^ 41 * (3 ^ h * u) - 1) := h41_34.symm
    _ ↔ P (3 ^ 31 * (3 ^ h * u) - 1) := h41_31
    _ ↔ P (3 ^ 38 * (3 ^ h * u) - 1) := h38_31.symm
    _ ↔ P (3 ^ (h + 37) * (3 * u) - 1) := (shallowLong_labelEq (shallowLong_index h u)).symm

#print axioms triplingAgreement_of_shallowLongReturn

end CollatzConjecture
