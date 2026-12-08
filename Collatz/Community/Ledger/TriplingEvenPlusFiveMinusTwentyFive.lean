import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.TriplingInitialInterval38

/-!
# Even `3n+5` sector, family `O` near `-25`: the `-17` gate pays heights `40 ≤ H ≤ 49`

On the physical family `v = 935833603 + 1549681956 i`, `2^51 v = 81 B + 509`,
`2^17 n + 108799 = 3^38 v`, write `y = 3n+5 = 2^H u - 25` with `u` odd and `40 ≤ H ≤ 49`.
Put `a = 2^(H-22) u`, so `y = 2^22 a - 25`. Then

* `T^10 y = G := 729 * 4096 * a - 17` (the `-25` orbit reaches the `-17` cycle in ten steps);
* `G ≡ 1 (mod 9)`, `G < B` (ratio about `0.792`), and `G` is light: `v₂(G+17) ∈ [30,39]` and
  `v₃(G+17) = 7`, so `extendedTriplingWeight G = G` and clause 3 gives `W G ≤ G`;
* `T^12 (9G - 1) = 3^11 a - 1 = T^11 (2048 a - 1)` (the `-154` orbit reaches `-1` in twelve steps
  with three odd steps, and the `-1` tower);
* `38 (2048 a - 1) < B`, so `TriplingInitialInterval38.initial_interval` pays `2048 a - 1`.

Hence `P y ↔ P G ↔ P (9G-1) ↔ P (2048 a - 1) ↔ P 1`.
Findings page 165, part think-5045704d31de (n-9d4f722b5c).
-/

namespace CollatzConjecture.TriplingEvenPlusFiveMinusTwentyFive

open Function

private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem three_adic {n v a : ℕ} (hn : 131072 * n + 108799 = 1350851717672992089 * v)
    (line : 3 * n + 5 + 25 = 4194304 * a) : a % 9 ≠ 0 := by
  have h9 : (131072 * n + 108799) % 9 = 0 := by
    rw [hn, show (1350851717672992089:ℕ) = 9 * 150094635296999121 by norm_num, mul_assoc,
      Nat.mul_mod_right]
  clear hn
  have hn9 : n % 9 = 4 := by clear line; omega
  intro ha
  obtain ⟨k, rfl⟩ : 9 ∣ a := Nat.dvd_of_mod_eq_zero ha
  clear h9; omega

private theorem bounds {n v a B : ℕ} (par : 2251799813685248 * v = 81 * B + 509)
    (hn : 131072 * n + 108799 = 1350851717672992089 * v)
    (line : 3 * n + 5 + 25 = 4194304 * a) (ha : 262144 ≤ a) :
    2985984 * a < B + 17 ∧ 38 * (2048 * a) < B + 38 := by
  constructor <;> nlinarith

set_option maxHeartbeats 4000000 in
private theorem light {a : ℕ} (h18 : a % 262144 = 0) (h28 : a % 268435456 ≠ 0) (h9 : a % 9 ≠ 0) :
    extendedTriplingWeight (729 * (4096 * a) - 17) = 729 * (4096 * a) - 17 := by
  obtain ⟨k, rfl⟩ : 262144 ∣ a := Nat.dvd_of_mod_eq_zero h18
  have hk : k % 1024 ≠ 0 := by
    intro h; apply h28; obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h; omega
  have hk3 : k % 9 ≠ 0 := by
    intro h; apply h9; obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h; omega
  clear h18 h28 h9
  have e : 729 * (4096 * (262144 * k)) - 17 = 782757789696 * k - 17 := by ring_nf
  rw [e]
  generalize hG : 782757789696 * k - 17 = G
  have hG' : G + 17 = 782757789696 * k := by omega
  clear hG
  unfold extendedTriplingWeight
  split_ifs <;> omega

private theorem cofactor {H u : ℕ} (hH : 40 ≤ H) (hH' : H ≤ 49) (hu : Odd u) :
    2^(H-22) * u % 262144 = 0 ∧ 2^(H-22) * u % 268435456 ≠ 0 := by
  obtain ⟨k, rfl⟩ := hu
  interval_cases H <;> norm_num <;> omega

set_option maxHeartbeats 4000000 in
theorem oMinusTwentyFive_gate {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {i v B n H u : ℕ}
    (phys : v = 935833603 + 1549681956 * i) (par : 2^51 * v = 81 * B + 509)
    (hn : 2^17 * n + 108799 = 3^38 * v) (hH : 40 ≤ H) (hH' : H ≤ 49) (hu : Odd u)
    (line : 3 * n + 5 + 25 = 2^H * u) (below : TriplingAgreementBelowWith W P B) :
    P (3 * n + 5) ↔ P 1 := by
  norm_num at par hn
  have hab := cofactor hH hH' hu
  have hX : 2^H * u = 4194304 * (2^(H-22) * u) := by
    rw [← mul_assoc, show (4194304:ℕ) = 2^22 by norm_num, ← pow_add]
    congr 2; omega
  generalize 2^(H-22) * u = a at hab hX
  rw [hX] at line
  clear hX phys hu hH hH'
  have ha0 : 262144 ≤ a := by
    obtain ⟨h1, h2⟩ := hab
    clear par hn line below; omega
  have h9 := three_adic hn line
  obtain ⟨hb1, hb2⟩ := bounds par hn line ha0
  clear par hn
  have hwB : B ≤ W B := (extendedTriplingWeight_ge B).trans (hw.1 B)
  -- first join: T^10 y = G
  have j1 : P (3 * n + 5) ↔ P (729 * (4096 * a) - 17) := by
    have e : 3 * n + 5 = 999 + 2^10 * (4096 * a - 1) := by
      clear hab h9 hb1 hb2 hwB below; omega
    have h := label hp 10 (999 + 2^10 * (4096 * a - 1))
    have h1 : shortcutStep^[10] 999 = 712 := by decide
    have h2 : shortcutSlope 10 999 = 729 := by decide
    rw [shortcutIterate_add_pow, h1, h2] at h
    have e2 : 712 + 729 * (4096 * a - 1) = 729 * (4096 * a) - 17 := by
      clear hab h9 hb1 hb2 hwB below line; omega
    rw [e2] at h
    rw [e]; exact h
  -- the gate G
  have hG : P (729 * (4096 * a) - 17) ↔ P (9 * (729 * (4096 * a) - 17) - 1) := by
    have he := light hab.1 hab.2 h9
    have h4 : 729 * (4096 * a) - 17 ≠ 0 ∧ (729 * (4096 * a) - 17) % 4 ≠ 1 ∧
        (729 * (4096 * a) - 17) % 262144 ≠ 194543 ∧ (729 * (4096 * a) - 17) % 9 = 1 ∧
        729 * (4096 * a) - 17 < B := by
      obtain ⟨h18, _⟩ := hab
      clear line h9 hb2 hwB below; omega
    obtain ⟨hpos, hm4, hm2, hm9, hlt⟩ := h4
    have hlight := hw.2.2 _ he (Or.inl hm4) hm2
    exact below _ (Nat.pos_of_ne_zero hpos) hm9
      (lt_of_le_of_lt hlight (lt_of_lt_of_le hlt hwB))
  -- second join: T^12 (9G-1) = 177147 a - 1
  have j2 : P (9 * (729 * (4096 * a) - 17) - 1) ↔ P (177147 * a - 1) := by
    have e : 9 * (729 * (4096 * a) - 17) - 1 = 3942 + 2^12 * (6561 * a - 1) := by
      clear hab h9 hb1 hb2 hwB below line; omega
    have h := label hp 12 (3942 + 2^12 * (6561 * a - 1))
    have h1 : shortcutStep^[12] 3942 = 26 := by decide
    have h2 : shortcutSlope 12 3942 = 27 := by decide
    rw [shortcutIterate_add_pow, h1, h2] at h
    have e2 : 26 + 27 * (6561 * a - 1) = 177147 * a - 1 := by
      clear hab h9 hb1 hb2 hwB below line; omega
    rw [e2] at h
    rw [e]; exact h
  -- the -1 tower: T^11 (2048 a - 1) = 177147 a - 1
  have j3 : P (2048 * a - 1) ↔ P (177147 * a - 1) := by
    have e : 2048 * a - 1 = 2047 + 2^11 * (a - 1) := by
      clear hab h9 hb1 hb2 hwB below line; omega
    have h := label hp 11 (2047 + 2^11 * (a - 1))
    have h1 : shortcutStep^[11] 2047 = 177146 := by decide
    have h2 : shortcutSlope 11 2047 = 177147 := by decide
    rw [shortcutIterate_add_pow, h1, h2] at h
    have e2 : 177146 + 177147 * (a - 1) = 177147 * a - 1 := by
      clear hab h9 hb1 hb2 hwB below line; omega
    rw [e2] at h
    rw [e]; exact h
  have hd1 : 0 < 2048 * a - 1 := by clear hab h9 hb1 hb2 hwB below line; omega
  have hd2 : 38 * (2048 * a - 1) < B := by clear hab h9 hb1 hwB below line; omega
  have d := TriplingInitialInterval38.initial_interval hp hw below hd1 (lt_of_lt_of_le hd2 hwB)
  exact j1.trans (hG.trans (j2.trans (j3.symm.trans d)))

#print axioms oMinusTwentyFive_gate

end CollatzConjecture.TriplingEvenPlusFiveMinusTwentyFive
