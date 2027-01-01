import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

namespace CollatzConjecture.TriplingPhysicalBitHorizonSandwich
open Function
open CollatzConjecture.TriplingPhysicalBitHorizonWords

/-! The goal's physical event `Paid` (a positive source, a clock within the binary horizon
`B.log2 + 1`, the original wallet `K * y ≤ B`, and an ordinary shortcut trajectory ending at
`a * B - 1`) is sandwiched between the exact finite union `Low` of paying word classes of length
at most `M` and that union plus the tail candidates `High`, for every `B > K * 3 ^ M`. The strict
wallet has the same sandwich. `Low` is monotone in `M` and periodic in `B` with period `3 ^ M`. -/

/-- The parity word of the first `m` shortcut steps from `y`, in forward order; `true` means odd. -/
def word : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, y =>
    if y % 2 = 1 then true :: word m (shortcutStep y) else false :: word m (shortcutStep y)

private theorem word_odd (m y : ℕ) (h : y % 2 = 1) :
    word (m + 1) y = true :: word m (shortcutStep y) := if_pos h

private theorem word_even (m y : ℕ) (h : ¬ y % 2 = 1) :
    word (m + 1) y = false :: word m (shortcutStep y) := if_neg h

theorem word_length (m y : ℕ) : (word m y).length = m := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    by_cases hy : y % 2 = 1
    · rw [word_odd m y hy, List.length_cons, ih]
    · rw [word_even m y hy, List.length_cons, ih]

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem route_nil (y X : ℕ) : Route [] y X ↔ y = X := Iff.rfl

private theorem route_false (w : List Bool) (y X : ℕ) :
    Route (false :: w) y X ↔ ∃ x, y = 2 * x ∧ Route w x X := Iff.rfl

private theorem route_true (w : List Bool) (y X : ℕ) :
    Route (true :: w) y X ↔ ∃ x, 3 * y + 1 = 2 * x ∧ Route w x X := Iff.rfl

/-- Every ordinary shortcut trajectory follows its own parity word. -/
theorem word_route (m y : ℕ) : Route (word m y) y (shortcutStep^[m] y) := by
  induction m generalizing y with
  | zero => exact (route_nil y _).mpr rfl
  | succ m ih =>
    rw [iterate_succ_apply]
    by_cases hy : y % 2 = 1
    · rw [word_odd m y hy]
      refine (route_true _ _ _).mpr ⟨shortcutStep y, ?_, ih _⟩
      have ne : ¬ Even y := by rw [Nat.even_iff]; omega
      rw [step_def, if_neg ne]; omega
    · rw [word_even m y hy]
      refine (route_false _ _ _).mpr ⟨shortcutStep y, ?_, ih _⟩
      have ev : Even y := by rw [Nat.even_iff]; omega
      rw [step_def, if_pos ev]; omega

/-- The exact finite union at level `M`: some word of length at most `M` is 3-adically
compatible with the endpoint `a * B - 1` and its gain pays `a * K`. -/
def Low (a K M B : ℕ) : Prop :=
  ∃ w : List Bool, w.length ≤ M ∧
    2 ^ w.length * (a * B - 1) ≡ offset w [MOD 3 ^ odds w] ∧ a * K * 2 ^ w.length ≤ 3 ^ odds w

/-- The tail candidates above `M`: a compatible word inside the binary horizon with gain
at least one. -/
def High (a M B : ℕ) : Prop :=
  ∃ w : List Bool, M < w.length ∧ w.length ≤ B.log2 + 1 ∧
    2 ^ w.length * (a * B - 1) ≡ offset w [MOD 3 ^ odds w] ∧ 2 ^ w.length ≤ 3 ^ odds w

/-- The physical event with the weak wallet `K * y ≤ B`. -/
def Paid (a K B : ℕ) : Prop :=
  ∃ y m, 0 < y ∧ m ≤ B.log2 + 1 ∧ K * y ≤ B ∧ shortcutStep^[m] y = a * B - 1

/-- The physical event with the strict wallet `K * y < B`. -/
def PaidStrict (a K B : ℕ) : Prop :=
  ∃ y m, 0 < y ∧ m ≤ B.log2 + 1 ∧ K * y < B ∧ shortcutStep^[m] y = a * B - 1

theorem paidStrict_paid {a K B : ℕ} : PaidStrict a K B → Paid a K B := by
  rintro ⟨y, m, yp, clock, fee, path⟩
  exact ⟨y, m, yp, clock, fee.le, path⟩

/-- Lower half: every member of the finite union is a strict physical success. -/
theorem low_paidStrict {a K M B : ℕ} (ap : 0 < a) (kp : 0 < K) (large : K * 3 ^ M < B) :
    Low a K M B → PaidStrict a K B := by
  rintro ⟨w, hlen, hcong, hgain⟩
  have bp : 0 < B := by omega
  have pw : 3 ^ w.length ≤ 3 ^ M := Nat.pow_le_pow_right (by decide) hlen
  have large' : K * 3 ^ w.length < B := lt_of_le_of_lt (Nat.mul_le_mul_left K pw) large
  obtain ⟨y, yp, _, route⟩ := (exact_large w ap kp bp large').mpr ⟨hcong, hgain⟩
  obtain ⟨path, odd⟩ := itinerary route
  have part : 3 ^ odds w * 2 ^ (w.length - odds w) ≤ 3 ^ w.length := calc
    _ ≤ 3 ^ odds w * 3 ^ (w.length - odds w) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (odds_le w)]
  have big := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K part) large'
  have econ := (TriplingMixedInverseWalletSlope.priced_affine_orbit ap kp bp path
    (by simpa only [odd, Nat.mul_assoc] using big)).1
  have econ' : K * y < B ↔ a * K * 2 ^ w.length ≤ 3 ^ odds w := by
    simpa only [odd] using econ
  have h2 : 2 ^ w.length ≤ B := calc
    2 ^ w.length ≤ 3 ^ w.length := Nat.pow_le_pow_left (by decide) _
    _ ≤ K * 3 ^ w.length := Nat.le_mul_of_pos_left _ kp
    _ ≤ B := large'.le
  have hlog : w.length ≤ B.log2 := (Nat.le_log2 (by omega : B ≠ 0)).mpr h2
  exact ⟨y, w.length, yp, by omega, econ'.mpr hgain, path⟩

/-- Upper half: every weak physical success is in the finite union or is a tail candidate. -/
theorem paid_low_or_high {a K M B : ℕ} (ha : 3 ≤ a) (hK : 196609 ≤ K)
    (large : K * 3 ^ M < B) : Paid a K B → Low a K M B ∨ High a M B := by
  rintro ⟨y, m, yp, clock, fee, path⟩
  have bp : 0 < B := by omega
  have ap : 0 < a := by omega
  have kp : 0 < K := by omega
  have route : Route (word m y) y (a * B - 1) := by
    rw [← path]; exact word_route m y
  have len := word_length m y
  have cong : 2 ^ (word m y).length * (a * B - 1) ≡
      offset (word m y) [MOD 3 ^ odds (word m y)] := by
    rw [(route_iff _ _ _).mp route]
    exact Nat.mul_add_mod _ _ _
  by_cases hm : m ≤ M
  · left
    have pw : 3 ^ (word m y).length ≤ 3 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    have large' : K * 3 ^ (word m y).length < B :=
      lt_of_le_of_lt (Nat.mul_le_mul_left K pw) large
    exact ⟨word m y, by omega,
      (exact_large (word m y) ap kp bp large').mp ⟨y, yp, fee, route⟩⟩
  · right
    have wallet : 196609 * y ≤ B := le_trans (Nat.mul_le_mul_right y hK) fee
    have gain := actual_gain ha bp wallet clock path
    have odd := (itinerary route).2
    rw [len] at odd
    rw [odd] at gain
    exact ⟨word m y, by omega, by omega, cong, by rw [len]; exact gain⟩

theorem low_mono {a K M M' B : ℕ} (h : M ≤ M') : Low a K M B → Low a K M' B := by
  rintro ⟨w, hlen, hc, hg⟩
  exact ⟨w, hlen.trans h, hc, hg⟩

private theorem cong_shift {a M B t : ℕ} (w : List Bool) (hlen : w.length ≤ M)
    (ap : 0 < a) (bp : 0 < B) :
    (2 ^ w.length * (a * (B + 3 ^ M * t) - 1) ≡ offset w [MOD 3 ^ odds w]) ↔
    (2 ^ w.length * (a * B - 1) ≡ offset w [MOD 3 ^ odds w]) := by
  have ho : odds w ≤ M := (odds_le w).trans hlen
  have h3 : (3 : ℕ) ^ M = 3 ^ odds w * 3 ^ (M - odds w) := by
    rw [← pow_add, Nat.add_sub_of_le ho]
  have pos : 0 < a * B := Nat.mul_pos ap bp
  have e1 : a * (B + 3 ^ M * t) - 1 = (a * B - 1) + a * (3 ^ M * t) := by
    rw [Nat.mul_add]; omega
  have key : 2 ^ w.length * (a * (B + 3 ^ M * t) - 1)
      = 2 ^ w.length * (a * B - 1)
        + 3 ^ odds w * (2 ^ w.length * a * 3 ^ (M - odds w) * t) := by
    rw [e1, h3]; ring
  show 2 ^ w.length * (a * (B + 3 ^ M * t) - 1) % 3 ^ odds w = offset w % 3 ^ odds w ↔
    2 ^ w.length * (a * B - 1) % 3 ^ odds w = offset w % 3 ^ odds w
  rw [key, Nat.add_mul_mod_self_left]

/-- The finite union at level `M` depends only on `B` modulo `3 ^ M`. -/
theorem low_add_period {a K M B t : ℕ} (ap : 0 < a) (bp : 0 < B) :
    Low a K M (B + 3 ^ M * t) ↔ Low a K M B := by
  constructor
  · rintro ⟨w, hlen, hc, hg⟩
    exact ⟨w, hlen, (cong_shift w hlen ap bp).mp hc, hg⟩
  · rintro ⟨w, hlen, hc, hg⟩
    exact ⟨w, hlen, (cong_shift w hlen ap bp).mpr hc, hg⟩

/-- On the physical progression `B = 10 + 144 * (r + q * n)` the finite union at level `M`
is periodic in `n` with period `3 ^ M`. -/
theorem physical_period {a K M : ℕ} (r q n : ℕ) (ap : 0 < a) :
    Low a K M (10 + 144 * (r + q * (n + 3 ^ M))) ↔ Low a K M (10 + 144 * (r + q * n)) := by
  rw [show 10 + 144 * (r + q * (n + 3 ^ M)) = (10 + 144 * (r + q * n)) + 3 ^ M * (144 * q) by ring]
  exact low_add_period ap (by omega)

/-- The sandwich on the physical progression, for both original upper endpoints and both
wallets: finite union ⊆ strict successes ⊆ weak successes ⊆ finite union ∪ tail candidates. -/
theorem physical_sandwich {a r q n M : ℕ} (ha : a = 6 ∨ a = 9)
    (large : 196609 * 3 ^ M < 10 + 144 * (r + q * n)) :
    (Low a 196609 M (10 + 144 * (r + q * n)) → PaidStrict a 196609 (10 + 144 * (r + q * n))) ∧
    (PaidStrict a 196609 (10 + 144 * (r + q * n)) → Paid a 196609 (10 + 144 * (r + q * n))) ∧
    (Paid a 196609 (10 + 144 * (r + q * n)) →
      Low a 196609 M (10 + 144 * (r + q * n)) ∨ High a M (10 + 144 * (r + q * n))) :=
  ⟨low_paidStrict (by omega) (by decide) large, paidStrict_paid,
    paid_low_or_high (by omega) (le_refl _) large⟩

#print axioms word_route
#print axioms low_paidStrict
#print axioms paid_low_or_high
#print axioms low_add_period
#print axioms physical_sandwich
end CollatzConjecture.TriplingPhysicalBitHorizonSandwich
