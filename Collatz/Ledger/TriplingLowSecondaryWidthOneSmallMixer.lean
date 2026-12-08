import Collatz.Ledger.TriplingClockFortyFiveShallow

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private theorem smallMixer_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem smallMixer_replay (j k seed slice dest stride : ℕ)
    (hbase : shortcutStep^[k] seed = dest) (hslope : shortcutSlope k seed * slice = stride) :
    shortcutStep^[k] (seed + (2 ^ k * slice) * j) = dest + stride * j := by
  rw [Nat.mul_assoc, shortcutIterate_add_pow, hbase, ← Nat.mul_assoc, hslope]

private theorem smallMixer_weight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (h0 : c % 16 ≠ 0) (h1 : c % 16 ≠ 1) (h8 : c % 16 ≠ 8) (h15 : c % 16 ≠ 15)
    (hf : c % 4 ≠ 1) (ht1 : c % 243 ≠ 1) (ht17 : c % 243 ≠ 226) : W c = c := by
  have avoid (m n r : ℕ) (hm : n ∣ m) (hr : c % n ≠ r % n) : c % m ≠ r := by
    intro h
    apply hr
    rw [← h, Nat.mod_mod_of_dvd c hm]
  have hbase : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h1, avoid 8192 16 2031 (by decide) h15,
      avoid 4782969 243 1 (by decide) ht1, avoid 4782969 243 4782952 (by decide) ht17,
      avoid 1099511627776 16 1099511627775 (by decide) h15,
      avoid 1099511627776 16 1099511627759 (by decide) h15,
      avoid 1099511627776 16 1099511627768 (by decide) h8,
      avoid 1099511627776 16 0 (by decide) h0, ite_false, one_mul]
  exact le_antisymm (hW.2.2 c hbase (Or.inl hf) (avoid 262144 16 194543 (by decide) h15))
    ((extendedTriplingWeight_ge c).trans (hW.1 c))

private theorem smallMixer_join {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b A B L M R k kA kB : ℕ}
    (hbelow : TriplingAgreementBelowWith W P b)
    (hA : 0 < A ∧ A % 9 = 1 ∧ W A < W b) (hB : 0 < B ∧ B % 9 = 1 ∧ W B < W b)
    (hl : shortcutStep^[k] b = L) (hr : shortcutStep^[k] (9 * b - 1) = R)
    (hal : shortcutStep^[kA] A = M) (har : shortcutStep^[kA] (9 * A - 1) = R)
    (hbl : shortcutStep^[kB] B = L) (hbr : shortcutStep^[kB] (9 * B - 1) = M) :
    P b ↔ P (9 * b - 1) :=
  (smallMixer_label hp hl).trans ((smallMixer_label hp hbl).symm.trans
    ((hbelow B hB.1 hB.2.1 hB.2.2).trans ((smallMixer_label hp hbr).trans
    ((smallMixer_label hp hal).symm.trans ((hbelow A hA.1 hA.2.1 hA.2.2).trans
    ((smallMixer_label hp har).trans (smallMixer_label hp hr).symm))))))

/-- Two complete short rows with the same two-comparison replay. The first
comparison meets the neighboring labels at `3*p+1` and `9*p+1`; the second
compares `9*p+1` with `p`. Both prices fit the fully charged parent. -/
theorem triplingAgreement_of_clockFourPhaseTwoH1DepthFourOrFive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hguard : b % 9216 = 3241 ∨ b % 18432 = 7849)
    (hcharged : 1048576 * b ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  rcases hguard with h | h
  · let j := b / 9216
    have hb : b = 3241 + 9216 * j := by dsimp [j]; omega
    let A := 350182 + 995328 * j
    let B := 239061898 + 679477248 * j
    have hWA : W A = A := smallMixer_weight hW (by dsimp [A]; omega) (by dsimp [A]; omega)
      (by dsimp [A]; omega) (by dsimp [A]; omega) (by dsimp [A]; omega)
      (by dsimp [A]; omega) (by dsimp [A]; omega)
    have hWB : W B = B := by
      have hmod : B % 81 = 37 := by dsimp [B]; omega
      have ht : (B % 243) % 81 = 37 := (Nat.mod_mod_of_dvd B (by decide)).trans hmod
      exact smallMixer_weight hW (by dsimp [B]; omega) (by dsimp [B]; omega)
        (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by omega) (by omega)
    refine smallMixer_join hp (A := A) (B := B) (k := 10) (kA := 12) (kB := 23)
      (L := 20776 + 59049 * j) (M := 62326 + 177147 * j) (R := 6925 + 19683 * j) hbelow
      ⟨by dsimp [A]; omega, by dsimp [A]; omega, by rw [hWA]; dsimp [A]; omega⟩
      ⟨by dsimp [B]; omega, by dsimp [B]; omega, by rw [hWB]; dsimp [B]; omega⟩ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hb]; exact smallMixer_replay j 10 3241 9 20776 59049 (by decide) (by decide)
    · rw [show 9 * b - 1 = 29168 + (2 ^ 10 * 81) * j by omega]
      exact smallMixer_replay j 10 29168 81 6925 19683 (by decide) (by decide)
    · exact smallMixer_replay j 12 350182 243 62326 177147 (by decide) (by decide)
    · rw [show 9 * A - 1 = 3151637 + (2 ^ 12 * 2187) * j by dsimp [A]; omega]
      exact smallMixer_replay j 12 3151637 2187 6925 19683 (by decide) (by decide)
    · exact smallMixer_replay j 23 239061898 81 20776 59049 (by decide) (by decide)
    · rw [show 9 * B - 1 = 2151557081 + (2 ^ 23 * 729) * j by dsimp [B]; omega]
      exact smallMixer_replay j 23 2151557081 729 62326 177147 (by decide) (by decide)
  · let j := b / 18432
    have hb : b = 7849 + 18432 * j := by dsimp [j]; omega
    let A := 1271782 + 2985984 * j
    let B := 192934999 + 452984832 * j
    have hWA : W A = A := smallMixer_weight hW (by dsimp [A]; omega) (by dsimp [A]; omega)
      (by dsimp [A]; omega) (by dsimp [A]; omega) (by dsimp [A]; omega)
      (by dsimp [A]; omega) (by dsimp [A]; omega)
    have hWB : W B = B := by
      have hmod : B % 27 = 19 := by dsimp [B]; omega
      have ht : (B % 243) % 27 = 19 := (Nat.mod_mod_of_dvd B (by decide)).trans hmod
      exact smallMixer_weight hW (by dsimp [B]; omega) (by dsimp [B]; omega)
        (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by omega) (by omega)
    refine smallMixer_join hp (A := A) (B := B) (k := 11) (kA := 12) (kB := 24)
      (L := 75451 + 177147 * j) (M := 226351 + 531441 * j) (R := 25150 + 59049 * j) hbelow
      ⟨by dsimp [A]; omega, by dsimp [A]; omega, by rw [hWA]; dsimp [A]; omega⟩
      ⟨by dsimp [B]; omega, by dsimp [B]; omega, by rw [hWB]; dsimp [B]; omega⟩ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hb]; exact smallMixer_replay j 11 7849 9 75451 177147 (by decide) (by decide)
    · rw [show 9 * b - 1 = 70640 + (2 ^ 11 * 81) * j by omega]
      exact smallMixer_replay j 11 70640 81 25150 59049 (by decide) (by decide)
    · exact smallMixer_replay j 12 1271782 729 226351 531441 (by decide) (by decide)
    · rw [show 9 * A - 1 = 11446037 + (2 ^ 12 * 6561) * j by dsimp [A]; omega]
      exact smallMixer_replay j 12 11446037 6561 25150 59049 (by decide) (by decide)
    · exact smallMixer_replay j 24 192934999 27 75451 177147 (by decide) (by decide)
    · rw [show 9 * B - 1 = 1736414990 + (2 ^ 24 * 243) * j by dsimp [B]; omega]
      exact smallMixer_replay j 24 1736414990 243 226351 531441 (by decide) (by decide)

#print axioms triplingAgreement_of_clockFourPhaseTwoH1DepthFourOrFive

end CollatzConjecture
