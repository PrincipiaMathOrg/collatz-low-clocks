import Collatz.Community.Ledger.BjUniqueEntrance
import Collatz.Community.Ledger.PairedAffineMerger
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Short-shift overlap of the two branches (Two branches B, n-016d6fa415, Proposition U)

@mali's note n-016d6fa415 (part m-d287d8d1d446 of n-a3364890cb) bounds the overlap
`S_j(h) = Σ_q u_j(q) v_j(q+h)` of the two populations of `BjDefinitions` by the measure of pairs
that have not merged affinely. All objects are the landed ones: `prog q = 10021 + 13122 q`,
`FirstArrival`, `predB` from `BjDefinitions`, and the shortcut map.

* `run_pow`, `arrival_clock`: after the last odd state `b` with `3b+1 = 2^e m`, the orbit is
  `2^(e-1) m, ..., m`, so the arrival clock is `t = s₀ + e`.
* `support` (Lemma 1 of the note): if `prog q` arrives through `b` and `4 prog q' + 1` through
  `4b+1`, then `T^r z(q) ≠ T^r z(q')` for every `r` with `10 r + 180 ≤ 48 j`, where
  `z(q) = T prog q = T^3 (4 prog q + 1) = 15032 + 19683 q`.
* `AffMerged s x y` (Lemma 2): equal odd counts and equal values at some clock `r ≤ s`.
  `affMerged_mod`: this depends only on `x mod 2^s` for the pair `(x, x+K)`.
* `card_filter_z_le`: each residue class mod `2^s` holds at most `L/2^s + 1` of the `z(q)`, `q < L`.
* `S_le`, `S'_le` (Proposition U, both signs of the shift) and `S_le_two`, `S'_le_two`: for `j ≥ 20`,
  `S_j(±h) ≤ 2 · #{x < 2^(j-16) : (x, x + 19683h) not merged by clock j-16}`
  `= 2 · 2^(j-16) π_(j-16)(19683h) ≤ 2 Q_v π_(j-16)(19683h)`.
* `S_zero`: the diagonal `S_j(0) = 0`.
-/

namespace TwoBranchShiftOverlap

open Finset BjDefinitions CollatzConjecture CollatzConjecture.PairedAffineMerger Classical

theorem shortcut_eq : shortcut = shortcutStep := by
  funext n
  show (if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) =
    (if Even n then n / 2 else (3 * n + 1) / 2)
  simp only [Nat.even_iff]

/-- The common image `z(q) = T p(q) = T^3 (4 p(q) + 1)`. -/
def z (q : ℕ) : ℕ := 15032 + 19683 * q

theorem T_prog (q : ℕ) : shortcutStep (prog q) = z q := by
  rw [shortcutStep_of_mod_two_eq_one (by show (10021 + 13122 * q) % 2 = 1; omega)]
  show (3 * (10021 + 13122 * q) + 1) / 2 = 15032 + 19683 * q
  omega

theorem T3_prog (q : ℕ) : shortcutStep^[3] (4 * prog q + 1) = z q := by
  have h1 : shortcutStep (4 * prog q + 1) = 2 * (2 * (15032 + 19683 * q)) := by
    rw [shortcutStep_of_mod_two_eq_one (by show (4 * (10021 + 13122 * q) + 1) % 2 = 1; omega)]
    show (3 * (4 * (10021 + 13122 * q) + 1) + 1) / 2 = _
    omega
  have h2 : shortcutStep (2 * (2 * (15032 + 19683 * q))) = 2 * (15032 + 19683 * q) := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  have h3 : shortcutStep (2 * (15032 + 19683 * q)) = 15032 + 19683 * q := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (4 * prog q + 1))) = z q
  rw [h1, h2, h3]
  rfl

/-- After an odd state `b` with `3b + 1 = 2^e m` the orbit halves down to `m`. -/
theorem run_pow {n b m e s₀ : ℕ} (hb : b % 2 = 1) (hbm : 3 * b + 1 = 2 ^ e * m)
    (hs : shortcutStep^[s₀] n = b) : ∀ i, 1 ≤ i → i ≤ e → shortcutStep^[s₀ + i] n = 2 ^ (e - i) * m
  | 0, h, _ => absurd h (by omega)
  | 1, _, he => by
      rw [Function.iterate_succ_apply', hs, shortcutStep_of_mod_two_eq_one hb, hbm]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [pow_succ, Nat.add_sub_cancel, mul_comm (2 ^ e') 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num)]
  | i + 2, _, he => by
      have ih := run_pow hb hbm hs (i + 1) (by omega) (by omega)
      rw [show s₀ + (i + 2) = s₀ + (i + 1) + 1 by omega, Function.iterate_succ_apply', ih]
      obtain ⟨c, hc⟩ : ∃ c, e - (i + 1) = c + 1 := ⟨e - (i + 1) - 1, by omega⟩
      rw [hc, show e - (i + 2) = c by omega, pow_succ, mul_comm (2 ^ c) 2, mul_assoc,
        shortcutStep_of_mod_two_eq_zero (by omega), Nat.mul_div_cancel_left _ (by norm_num)]

/-- The arrival clock is `s₀ + e`. -/
theorem arrival_clock {n b m e s₀ t : ℕ} (hb : b % 2 = 1) (hbm : 3 * b + 1 = 2 ^ e * m)
    (he : 1 ≤ e) (hm : m % 2 = 1) (hs : shortcutStep^[s₀] n = b) (hst : s₀ < t)
    (ht : shortcutStep^[t] n = m)
    (heven : ∀ r, s₀ < r → r < t → Even (shortcutStep^[r] n)) : t = s₀ + e := by
  rcases lt_trichotomy t (s₀ + e) with h | h | h
  · obtain ⟨i, rfl⟩ : ∃ i, t = s₀ + i := ⟨t - s₀, by omega⟩
    have := run_pow hb hbm hs i (by omega) (by omega)
    rw [ht] at this
    obtain ⟨c, hc⟩ : ∃ c, e - i = c + 1 := ⟨e - i - 1, by omega⟩
    rw [hc, pow_succ] at this
    have h2 : (2 ^ c * 2 * m) % 2 = 0 := by
      rw [mul_comm (2 ^ c) 2, mul_assoc]; exact Nat.mul_mod_right 2 _
    omega
  · exact h
  · have h1 := run_pow hb hbm hs e he le_rfl
    rw [Nat.sub_self, pow_zero, one_mul] at h1
    have h2 := heven (s₀ + e) (by omega) h
    rw [h1, Nat.even_iff] at h2
    omega

theorem iter_z (q r : ℕ) : shortcutStep^[r] (z q) = shortcutStep^[r + 1] (prog q) := by
  rw [Function.iterate_succ_apply, T_prog]

theorem iter_z' (q r : ℕ) : shortcutStep^[r] (z q) = shortcutStep^[r + 3] (4 * prog q + 1) := by
  rw [Function.iterate_add_apply, T3_prog]

/-- **Lemma 1 of n-016d6fa415 (support).** A start arriving through `b` and a start arriving
through `4b + 1` have distinct orbits from `z` through clock `4.8 j - 18`. -/
theorem support {j m e q q' : ℕ} (hm : Odd m) (he : Eligible m e)
    (hu : FirstArrival j m (predB m e) (prog q))
    (hv : FirstArrival j m (4 * predB m e + 1) (4 * prog q' + 1))
    {r : ℕ} (hr : 10 * r + 180 ≤ 48 * j) :
    shortcutStep^[r] (z q) ≠ shortcutStep^[r] (z q') := by
  obtain ⟨t, ht1, -, htm, hearly, s₀, hst, hsb, hseven⟩ := hu
  obtain ⟨t', ht1', -, htm', hearly', s₀', hst', hsb', hseven'⟩ := hv
  rw [shortcut_eq] at htm hearly hsb hseven htm' hearly' hsb' hseven'
  have hb := BjUniqueEntrance.predB_odd hm he
  have hbm := BjUniqueEntrance.three_predB_add_one he
  rw [Nat.odd_iff] at hb hm
  have he2 := he.1
  have he13 := he.2.1
  set b := predB m e
  have hcm : 3 * (4 * b + 1) + 1 = 2 ^ (e + 2) * m := by
    rw [show 2 ^ (e + 2) * m = 4 * (2 ^ e * m) by ring]; omega
  have hc : (4 * b + 1) % 2 = 1 := by omega
  have hclock := arrival_clock hb hbm (by omega) hm hsb hst htm hseven
  have hclock' := arrival_clock hc hcm (by omega) hm hsb' hst' htm' hseven'
  intro hz
  rw [iter_z, iter_z'] at hz
  -- the two orbits agree from clock `r` on
  have hagree : ∀ i, shortcutStep^[r + 1 + i] (prog q) =
      shortcutStep^[r + 3 + i] (4 * prog q' + 1) := by
    intro i
    have e1 : shortcutStep^[r + 1 + i] (prog q) = shortcutStep^[i] (shortcutStep^[r + 1] (prog q)) := by
      rw [show r + 1 + i = i + (r + 1) by ring, Function.iterate_add_apply]
    have e2 : shortcutStep^[r + 3 + i] (4 * prog q' + 1) =
        shortcutStep^[i] (shortcutStep^[r + 3] (4 * prog q' + 1)) := by
      rw [show r + 3 + i = i + (r + 3) by ring, Function.iterate_add_apply]
    rw [e1, e2, hz]
  -- equal arrival clocks
  have hA : t - (r + 1) = t' - (r + 3) := by
    rcases lt_trichotomy (t - (r + 1)) (t' - (r + 3)) with h | h | h
    · have h1 := hagree (t - (r + 1))
      rw [show r + 1 + (t - (r + 1)) = t by omega, htm] at h1
      have h2 := hearly' (r + 3 + (t - (r + 1))) (by omega)
      omega
    · exact h
    · have h1 := hagree (t' - (r + 3))
      rw [show r + 3 + (t' - (r + 3)) = t' by omega, htm'] at h1
      have h2 := hearly (r + 1 + (t' - (r + 3))) (by omega)
      omega
  -- at the clock of `b` the second orbit is at `2^e m`
  have hrun := run_pow hc hcm hsb' 2 (by omega) (by omega)
  rw [show e + 2 - 2 = e by omega] at hrun
  have h1 := hagree (s₀ - (r + 1))
  rw [show r + 1 + (s₀ - (r + 1)) = s₀ by omega, hsb,
    show r + 3 + (s₀ - (r + 1)) = s₀' + 2 by omega, hrun] at h1
  obtain ⟨c, hc'⟩ : ∃ c, e = c + 1 := ⟨e - 1, by omega⟩
  rw [hc', pow_succ] at h1
  have h2 : (2 ^ c * 2 * m) % 2 = 0 := by
    rw [mul_comm (2 ^ c) 2, mul_assoc]; exact Nat.mul_mod_right 2 _
  omega

/-- Lemma 2 of n-016d6fa415: `x` and `y` are affinely merged by clock `s` (equal odd counts and
equal values at some clock `r ≤ s`). For `y = x + k` with `T^r x = (3^(a_r) x + c_r)/2^r` this
is the note's `a_r = a'_r ∧ c_r = 3^(a_r) k + c'_r`. -/
def AffMerged (s x y : ℕ) : Prop :=
  ∃ r ≤ s, oddCount r x = oddCount r y ∧ shortcutStep^[r] x = shortcutStep^[r] y

/-- `2^s π_s(K)`: residues `x < 2^s` whose pair `(x, x + K)` is not merged by clock `s`. -/
noncomputable def unmerged (s K : ℕ) : ℕ :=
  ((range (2 ^ s)).filter fun x => ¬ AffMerged s x (x + K)).card

theorem affMerged_add (s x K M : ℕ) :
    AffMerged s (x + 2 ^ s * M) (x + 2 ^ s * M + K) ↔ AffMerged s x (x + K) := by
  have key : ∀ r ≤ s, (oddCount r (x + 2 ^ s * M) = oddCount r (x + 2 ^ s * M + K) ∧
      shortcutStep^[r] (x + 2 ^ s * M) = shortcutStep^[r] (x + 2 ^ s * M + K)) ↔
      (oddCount r x = oddCount r (x + K) ∧ shortcutStep^[r] x = shortcutStep^[r] (x + K)) := by
    intro r hr
    have e1 : x + 2 ^ s * M = x + 2 ^ r * (2 ^ (s - r) * M) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]
    have e2 : x + 2 ^ s * M + K = (x + K) + 2 ^ r * (2 ^ (s - r) * M) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hr]; ring
    obtain ⟨a1, a2⟩ := iter_add r x (2 ^ (s - r) * M)
    obtain ⟨b1, b2⟩ := iter_add r (x + K) (2 ^ (s - r) * M)
    rw [e2, e1, a1, a2, b1, b2]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, (key r hr).1 h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, (key r hr).2 h⟩

theorem affMerged_mod (s x K : ℕ) :
    AffMerged s x (x + K) ↔ AffMerged s (x % 2 ^ s) (x % 2 ^ s + K) := by
  conv_lhs => rw [← Nat.mod_add_div x (2 ^ s)]
  exact affMerged_add s (x % 2 ^ s) K (x / 2 ^ s)

/-- Each residue class mod `2^s` holds at most `L / 2^s + 1` of the points `z(q)`, `q < L`. -/
theorem card_filter_z_le (s L : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ P (x % 2 ^ s)) :
    ((range L).filter fun q => P (z q)).card ≤
      (L / 2 ^ s + 1) * ((range (2 ^ s)).filter P).card := by
  have hpos : 0 < 2 ^ s := by positivity
  calc ((range L).filter fun q => P (z q)).card
      ≤ (((range (2 ^ s)).filter P) ×ˢ range (L / 2 ^ s + 1)).card := by
        apply card_le_card_of_injOn (fun q => (z q % 2 ^ s, q / 2 ^ s))
        · intro q hq
          rw [mem_coe, mem_filter, mem_range] at hq
          rw [mem_coe, mem_product, mem_filter, mem_range, mem_range]
          exact ⟨⟨Nat.mod_lt _ hpos, (hP _).1 hq.2⟩,
            Nat.lt_succ_of_le (Nat.div_le_div_right hq.1.le)⟩
        · intro q _ q' _ h
          simp only [Prod.mk.injEq] at h
          have h1 : 19683 * q ≡ 19683 * q' [MOD 2 ^ s] :=
            Nat.ModEq.add_left_cancel' 15032 h.1
          have h2 : q ≡ q' [MOD 2 ^ s] :=
            Nat.ModEq.cancel_left_of_coprime
              (Nat.Coprime.pow_left s (by norm_num : Nat.Coprime 2 19683)) h1
          rw [← Nat.mod_add_div q (2 ^ s), ← Nat.mod_add_div q' (2 ^ s), h.2]
          rw [h2]
    _ = (L / 2 ^ s + 1) * ((range (2 ^ s)).filter P).card := by
        rw [card_product, card_range, mul_comm]

/-- The shift overlap `S_j(h) = Σ_q u_j(q) v_j(q + h)` for a shift `h ≥ 0`. -/
noncomputable def S (j m e h : ℕ) : ℕ :=
  ((range (2 ^ j)).filter fun q =>
    (prog q < 2 ^ j ∧ FirstArrival j m (predB m e) (prog q)) ∧
    (4 * prog (q + h) + 1 < 2 ^ j ∧
      FirstArrival j m (4 * predB m e + 1) (4 * prog (q + h) + 1))).card

/-- The shift overlap `S_j(-h) = Σ_q' v_j(q') u_j(q' + h)` for a shift `-h ≤ 0`. -/
noncomputable def S' (j m e h : ℕ) : ℕ :=
  ((range (2 ^ j)).filter fun q' =>
    (4 * prog q' + 1 < 2 ^ j ∧ FirstArrival j m (4 * predB m e + 1) (4 * prog q' + 1)) ∧
    (prog (q' + h) < 2 ^ j ∧ FirstArrival j m (predB m e) (prog (q' + h)))).card

theorem z_add (q h : ℕ) : z (q + h) = z q + 19683 * h := by
  show 15032 + 19683 * (q + h) = 15032 + 19683 * q + 19683 * h
  ring

theorem lt_of_v {j q : ℕ} (h : 4 * prog q + 1 < 2 ^ j) : q < 2 ^ j / 52488 + 1 := by
  have : 52488 * q < 2 ^ j := by
    have : 4 * prog q + 1 = 40085 + 52488 * q := by show 4 * (10021 + 13122 * q) + 1 = _; ring
    omega
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by norm_num)]
  omega

/-- **Proposition U of n-016d6fa415** (positive shift). -/
theorem S_le {j m e h s : ℕ} (hm : Odd m) (he : Eligible m e) (hs : 10 * s + 180 ≤ 48 * j) :
    S j m e h ≤ ((2 ^ j / 52488 + 1) / 2 ^ s + 1) * unmerged s (19683 * h) := by
  show _ ≤ _ * ((range (2 ^ s)).filter fun x => ¬ AffMerged s x (x + 19683 * h)).card
  refine le_trans ?_ (card_filter_z_le s (2 ^ j / 52488 + 1)
    (fun x => ¬ AffMerged s x (x + 19683 * h)) (fun x => not_congr (affMerged_mod s x _)))
  apply card_le_card
  intro q hq
  rw [mem_filter] at hq ⊢
  obtain ⟨-, ⟨-, hu⟩, ⟨hlt, hv⟩⟩ := hq
  refine ⟨mem_range.2 (lt_of_le_of_lt (Nat.le_add_right q h) (lt_of_v hlt)), ?_⟩
  rintro ⟨r, hr, -, heq⟩
  rw [← z_add] at heq
  exact support hm he hu hv (by omega) heq

/-- **Proposition U of n-016d6fa415** (negative shift). -/
theorem S'_le {j m e h s : ℕ} (hm : Odd m) (he : Eligible m e) (hs : 10 * s + 180 ≤ 48 * j) :
    S' j m e h ≤ ((2 ^ j / 52488 + 1) / 2 ^ s + 1) * unmerged s (19683 * h) := by
  show _ ≤ _ * ((range (2 ^ s)).filter fun x => ¬ AffMerged s x (x + 19683 * h)).card
  refine le_trans ?_ (card_filter_z_le s (2 ^ j / 52488 + 1)
    (fun x => ¬ AffMerged s x (x + 19683 * h)) (fun x => not_congr (affMerged_mod s x _)))
  apply card_le_card
  intro q' hq
  rw [mem_filter] at hq ⊢
  obtain ⟨-, ⟨hlt, hv⟩, ⟨-, hu⟩⟩ := hq
  refine ⟨mem_range.2 (lt_of_v hlt), ?_⟩
  rintro ⟨r, hr, -, heq⟩
  rw [← z_add] at heq
  exact support hm he hu hv (by omega) heq.symm

theorem div_le_one_of_ge_twenty {j : ℕ} (hj : 20 ≤ j) :
    (2 ^ j / 52488 + 1) / 2 ^ (j - 16) + 1 ≤ 2 := by
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (j - 16) := ⟨_, rfl⟩
  have hj' : 2 ^ j = 65536 * M := by
    rw [hM, show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have hM16 : 16 ≤ M := by
    rw [hM, show (16 : ℕ) = 2 ^ 4 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← hM, hj']
  have : (65536 * M / 52488 + 1) / M ≤ 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  omega

/-- Proposition U at `s = j - 16`: `S_j(h) ≤ 2 · 2^(j-16) π_(j-16)(19683 h)`. -/
theorem S_le_two {j m e h : ℕ} (hm : Odd m) (he : Eligible m e) (hj : 20 ≤ j) :
    S j m e h ≤ 2 * unmerged (j - 16) (19683 * h) :=
  (S_le hm he (by omega)).trans (Nat.mul_le_mul_right _ (div_le_one_of_ge_twenty hj))

theorem S'_le_two {j m e h : ℕ} (hm : Odd m) (he : Eligible m e) (hj : 20 ≤ j) :
    S' j m e h ≤ 2 * unmerged (j - 16) (19683 * h) :=
  (S'_le hm he (by omega)).trans (Nat.mul_le_mul_right _ (div_le_one_of_ge_twenty hj))

theorem unmerged_zero (s : ℕ) : unmerged s 0 = 0 := by
  rw [unmerged, card_eq_zero, filter_eq_empty_iff]
  intro x _ h
  exact h ⟨0, Nat.zero_le _, rfl, rfl⟩

/-- The diagonal `S_j(0) = 0` (n-a3364890cb). -/
theorem S_zero {j m e : ℕ} (hm : Odd m) (he : Eligible m e) (hj : 20 ≤ j) : S j m e 0 = 0 := by
  have := S_le_two (h := 0) hm he hj
  rw [mul_zero, unmerged_zero, mul_zero] at this
  omega

end TwoBranchShiftOverlap

#print axioms TwoBranchShiftOverlap.support
#print axioms TwoBranchShiftOverlap.affMerged_mod
#print axioms TwoBranchShiftOverlap.card_filter_z_le
#print axioms TwoBranchShiftOverlap.S_le_two
#print axioms TwoBranchShiftOverlap.S'_le_two
#print axioms TwoBranchShiftOverlap.S_zero
