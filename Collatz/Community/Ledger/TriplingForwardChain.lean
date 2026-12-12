import Collatz.Community.Ledger.TriplingForwardPrice

/-! # Forward-Chain Collapse, Exponential Deep Family, and Parametric Stop Schemes

We establish three foundational advances on `TriplingForwardPrice`:

1. **Full forward-chain collapse** (`chain_equiv`, `edge_of_meet_chain`,
   `reduction_chain`): Under `Odd m`, `1 < 2^h * m`, and `low : Below (price m h)`,
   the stopping equivalence propagates across the entire forward chain
   `1 ≤ j ≤ 2 * firstStop (3^h * m) + 1`, collapsing all intermediate targets
   `crest m (h + 1), ..., crest m (h + 2 * firstStop (3^h * m) + 1)` into a
   single equivalence class at cost `price m h`.
2. **Exponentially improved delayed-family bound** (`deep_forward`): Whenever
   `3^h * m = 1 + 2^M * q` (`Odd m`, `0 < q`) with `M ≥ 3 * h + 469`, we prove
   `15 ≤ dist (3^h * m)` (using `9^15 ≡ 185 (mod 512)`), and discharge BOTH
   `Funded (price m h) (crest m h)` and `Funded (price m h) (crest m (h + 1))`,
   yielding `Edge m h` at threshold `3 * h + 469` (beating `8 * (h + 2)` of
   `TriplingCofactorWindows.deep` for all `h ≥ 91`).
3. **Parametric forward-price architecture** (`ForwardStopScheme`,
   `ForwardStopScheme.reduction`, `ForwardStopScheme.chain_equiv`): Extracts the
   complete forward-price, interval, pay, close, and chain framework over any
   decidable `stop` predicate covering `(ℤ/2^K ℤ)*₁` in `< boundD` steps of `* 9`.
-/

namespace CollatzConjecture.TriplingForwardChain

open Function OneFamilyChainEndToEnd TriplingReturnWindows TriplingForwardPrice

private theorem reach_of_meet {x y : ℕ} (e : Meet x y) : ReachesOne x ↔ ReachesOne y := by
  obtain ⟨i, j, e⟩ := e
  have a := label_iterate reachesOne_shortcut_invariant i x
  rw [e] at a
  exact a.trans (label_iterate reachesOne_shortcut_invariant j y).symm

/-! ### Part 1: Canonical `firstStop` and Full Forward-Chain Collapse -/

private theorem stop_mod_512 (c : ℕ) : Stop c ↔ Stop (c % 512) := by
  unfold Stop
  have h4 : c % 4 = (c % 512) % 4 := (Nat.mod_mod_of_dvd c (by decide : 4 ∣ 512)).symm
  have h512 : (c % 512) % 512 = c % 512 := Nat.mod_mod _ _
  rw [h4, h512]

set_option maxRecDepth 262144
set_option maxHeartbeats 6000000

private def ninePowMod512 : ℕ → ℕ
  | 0 => 1
  | i + 1 => (9 * ninePowMod512 i) % 512

private theorem ninePowMod512_eq (i r : ℕ) :
    (9 ^ i * r) % 512 = (ninePowMod512 i * (r % 512)) % 512 := by
  induction i with
  | zero => simp [ninePowMod512]
  | succ i ih =>
      rw [pow_succ', mul_assoc, Nat.mul_mod 9 (9 ^ i * r) 512, ih]
      simp only [ninePowMod512]
      rw [← Nat.mul_mod 9 (ninePowMod512 i * (r % 512)) 512, ← mul_assoc,
        Nat.mul_mod (9 * ninePowMod512 i) (r % 512) 512, Nat.mod_mod r 512]

private theorem stop_within_64_mod :
    ∀ r < 512, ∃ i < 64, Stop ((ninePowMod512 i * r) % 512) := by
  have h0 : ∀ r < 128, ∃ i < 64, Stop ((ninePowMod512 i * r) % 512) := by decide
  have h1 : ∀ r < 128, ∃ i < 64, Stop ((ninePowMod512 i * (128 + r)) % 512) := by decide
  have h2 : ∀ r < 128, ∃ i < 64, Stop ((ninePowMod512 i * (256 + r)) % 512) := by decide
  have h3 : ∀ r < 128, ∃ i < 64, Stop ((ninePowMod512 i * (384 + r)) % 512) := by decide
  intro r hr
  by_cases c1 : r < 128
  · exact h0 r c1
  · by_cases c2 : r < 256
    · obtain ⟨i, hi, hs⟩ := h1 (r - 128) (by omega)
      refine ⟨i, hi, ?_⟩
      rwa [show 128 + (r - 128) = r by omega] at hs
    · by_cases c3 : r < 384
      · obtain ⟨i, hi, hs⟩ := h2 (r - 256) (by omega)
        refine ⟨i, hi, ?_⟩
        rwa [show 256 + (r - 256) = r by omega] at hs
      · obtain ⟨i, hi, hs⟩ := h3 (r - 384) (by omega)
        refine ⟨i, hi, ?_⟩
        rwa [show 384 + (r - 384) = r by omega] at hs

theorem stop_within_64 (c : ℕ) : ∃ i < 64, Stop (9 ^ i * c) := by
  obtain ⟨i, hi, hs⟩ := stop_within_64_mod (c % 512) (Nat.mod_lt _ (by decide))
  refine ⟨i, hi, ?_⟩
  rw [stop_mod_512, ninePowMod512_eq]
  exact hs

def firstStopAux (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if Stop c then 0 else firstStopAux (9 * c) k + 1

def firstStop (c : ℕ) : ℕ :=
  firstStopAux c 64

private theorem firstStopAux_lt {c k : ℕ} (h : ∃ i < k, Stop (9 ^ i * c)) :
    firstStopAux c k < k := by
  induction k generalizing c with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ k ih =>
      unfold firstStopAux
      by_cases hs : Stop c
      · rw [ite_eq_left hs]; exact Nat.pos_of_ne_zero (by omega)
      · rw [ite_eq_right hs]
        have h9 : ∃ i < k, Stop (9 ^ i * (9 * c)) := by
          obtain ⟨i, hi, hsi⟩ := h
          rcases i with _ | i
          · exact absurd (by simpa using hsi) hs
          · refine ⟨i, by omega, ?_⟩
            rwa [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring] at hsi
        exact Nat.succ_lt_succ (ih h9)

private theorem firstStopAux_spec {c k : ℕ} (h : ∃ i < k, Stop (9 ^ i * c)) :
    Stop (9 ^ firstStopAux c k * c) ∧ ∀ i < firstStopAux c k, ¬ Stop (9 ^ i * c) := by
  induction k generalizing c with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ k ih =>
      unfold firstStopAux
      by_cases hs : Stop c
      · rw [ite_eq_left hs]
        exact ⟨by simpa using hs, fun i hi => by omega⟩
      · rw [ite_eq_right hs]
        have h9 : ∃ i < k, Stop (9 ^ i * (9 * c)) := by
          obtain ⟨i, hi, hsi⟩ := h
          rcases i with _ | i
          · exact absurd (by simpa using hsi) hs
          · refine ⟨i, by omega, ?_⟩
            rwa [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring] at hsi
        obtain ⟨hs9, hmin9⟩ := ih h9
        refine ⟨?_, ?_⟩
        · rwa [show 9 ^ (firstStopAux (9 * c) k + 1) * c =
            9 ^ firstStopAux (9 * c) k * (9 * c) by ring]
        · intro i hi
          rcases i with _ | i
          · simpa using hs
          · rw [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring]
            exact hmin9 i (by omega)

theorem firstStop_lt (c : ℕ) : firstStop c < 64 :=
  firstStopAux_lt (stop_within_64 c)

theorem firstStop_stop (c : ℕ) : Stop (9 ^ firstStop c * c) :=
  (firstStopAux_spec (stop_within_64 c)).1

theorem firstStop_not_stop {c i : ℕ} (hi : i < firstStop c) : ¬ Stop (9 ^ i * c) :=
  (firstStopAux_spec (stop_within_64 c)).2 i hi

theorem firstStop_le_dist (c : ℕ) : firstStop c ≤ TriplingForwardPrice.dist c := by
  have hshift : ∀ k, k ≤ firstStop c →
      TriplingForwardPrice.dist c = TriplingForwardPrice.dist (9 ^ k * c) + k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hprev := ih (by omega)
        have hn : ¬ Stop (9 ^ k * c) := firstStop_not_stop (by omega)
        rw [hprev, shift hn]
        have h9 : 9 ^ (k + 1) * c = 9 * (9 ^ k * c) := by ring
        rw [h9]
        omega
  have := hshift (firstStop c) le_rfl
  omega

private theorem three_pow_add_two_mul (h i m : ℕ) :
    3 ^ (h + 2 * i) * m = 9 ^ i * (3 ^ h * m) := by
  rw [pow_add, pow_mul, show (3 ^ 2 : ℕ) = 9 by decide]
  ring

private theorem price_chain_lt {m h K : ℕ} (mp : 0 < m)
    (hnostop : ∀ i < K, ¬ Stop (3 ^ (h + 2 * i) * m)) :
    ∀ r, 1 ≤ r → r ≤ K → price m (h + 2 * r) < price m h := by
  intro r hr1 hrK
  induction r with
  | zero => omega
  | succ r ih =>
      have hn : ¬ Stop (3 ^ (h + 2 * r) * m) := hnostop r (by omega)
      have hstep : price m (h + 2 * r + 2) < price m (h + 2 * r) := cheaper mp hn
      have heq : h + 2 * (r + 1) = h + 2 * r + 2 := by omega
      rw [heq]
      rcases eq_or_lt_of_le (show 0 ≤ r by omega) with rfl | hrpos
      · simpa using hstep
      · exact hstep.trans (ih (by omega) (by omega))

private theorem edge_odd_offset {m k : ℕ} (om : Odd m)
    (hn : ¬ Stop (3 ^ k * m)) : Edge m (k + 1) := by
  have hmod1 : (3 ^ k * m) % 4 = 1 := by
    unfold Stop at hn
    omega
  have oc : Odd (3 ^ (k + 1) * m) := ((by decide : Odd (3 : ℕ)).pow).mul om
  have hs : Stop (3 ^ (k + 1) * m) := by
    unfold Stop
    left
    have hmul : 3 ^ (k + 1) * m = 3 * (3 ^ k * m) := by rw [pow_succ]; ring
    rw [hmul, Nat.mul_mod, hmod1]
    decide
  apply reach_of_meet
  rw [show crest m (k + 1 + 1) = 3 * (3 ^ (k + 1) * m) - 1 by
    unfold crest; rw [pow_succ]; ring_nf]
  exact stopped oc hs

private theorem edge_even_stop {m k : ℕ} (om : Odd m)
    (hs : Stop (3 ^ k * m)) : Edge m k := by
  have oc : Odd (3 ^ k * m) := ((by decide : Odd (3 : ℕ)).pow).mul om
  apply reach_of_meet
  rw [show crest m (k + 1) = 3 * (3 ^ k * m) - 1 by
    unfold crest; rw [pow_succ]; ring_nf]
  exact stopped oc hs

/-- Full forward-chain collapse along any prefix with `¬ Stop` at even steps `0 ≤ i < K`. -/
theorem chain_equiv_of_no_stop {m h K : ℕ} (om : Odd m) (p : 1 < 2 ^ h * m)
    (low : Below (price m h))
    (hnostop : ∀ i < K, ¬ Stop (3 ^ (h + 2 * i) * m)) :
    ∀ j, 1 ≤ j → j ≤ 2 * K + 1 →
      (ReachesOne (crest m (h + 1)) ↔ ReachesOne (crest m (h + j))) := by
  have mp : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have heven : ∀ r, 1 ≤ r → r ≤ K → Edge m (h + 2 * r) := by
    intro r hr1 hrK
    have hp1 : 1 < 2 ^ (h + 2 * r) * m := by
      have hpow : 2 ^ h ≤ 2 ^ (h + 2 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le p (Nat.mul_le_mul_right m hpow)
    exact low m (h + 2 * r) om hp1 (price_chain_lt mp hnostop r hr1 hrK)
  have hodd : ∀ i, i < K → Edge m (h + 2 * i + 1) := by
    intro i hi
    exact edge_odd_offset om (hnostop i hi)
  have hadj : ∀ s, 1 ≤ s → s ≤ 2 * K → Edge m (h + s) := by
    intro s hs1 hs2K
    rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨i, hi⟩
    · have hs_eq : s = 2 * r := by omega
      rw [hs_eq]
      exact heven r (by omega) (by omega)
    · have hs_eq : h + s = (h + 2 * i) + 1 := by omega
      rw [hs_eq]
      exact hodd i (by omega)
  intro j hj1 hj2K
  obtain ⟨t, rfl⟩ : ∃ t, j = 1 + t := ⟨j - 1, by omega⟩
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
      have hprev := ih (by omega) (by omega)
      have hedge : Edge m (h + (1 + t)) := hadj (1 + t) (by omega) (by omega)
      unfold Edge at hedge
      rw [show h + (1 + (t + 1)) = (h + (1 + t)) + 1 by omega]
      exact hprev.trans hedge

/-- Full forward-chain collapse along `[h + 1, h + 2 * firstStop (3^h * m) + 1]`. -/
theorem chain_equiv {m h : ℕ} (om : Odd m) (p : 1 < 2 ^ h * m)
    (low : Below (price m h)) :
    ∀ j, 1 ≤ j → j ≤ 2 * firstStop (3 ^ h * m) + 1 →
      (ReachesOne (crest m (h + 1)) ↔ ReachesOne (crest m (h + j))) := by
  apply chain_equiv_of_no_stop om p low
  intro i hi
  rw [three_pow_add_two_mul]
  exact firstStop_not_stop hi

theorem edge_of_meet_chain {m h j : ℕ} (om : Odd m) (p : 1 < 2 ^ h * m)
    (low : Below (price m h))
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * firstStop (3 ^ h * m) + 1)
    (hmeet : Meet (crest m h) (crest m (h + j))) :
    Edge m h := by
  have heq1 := reach_of_meet hmeet
  have heq2 := chain_equiv om p low j hj1 hj2
  exact heq1.trans heq2.symm

def RemainingChain : Prop :=
  ∀ m h, Odd m → 1 < 2 ^ h * m → ¬ Stop (3 ^ h * m) →
    (∀ j, 1 ≤ j → j ≤ 2 * firstStop (3 ^ h * m) + 1 →
      ¬ Meet (crest m h) (crest m (h + j))) →
    ¬ (Funded (price m h) (crest m h) ∧
        ∃ j, 1 ≤ j ∧ j ≤ 2 * firstStop (3 ^ h * m) + 1 ∧
          Funded (price m h) (crest m (h + j))) →
    Below (price m h) → Edge m h

theorem close_chain (rest : RemainingChain) (m h : ℕ) (om : Odd m)
    (p : 1 < 2 ^ h * m) (low : Below (price m h)) : Edge m h := by
  by_cases hs : Stop (3 ^ h * m)
  · exact edge_even_stop om hs
  by_cases hm : ∃ j, 1 ≤ j ∧ j ≤ 2 * firstStop (3 ^ h * m) + 1 ∧
      Meet (crest m h) (crest m (h + j))
  · obtain ⟨j, hj1, hj2, hmeet⟩ := hm
    exact edge_of_meet_chain om p low hj1 hj2 hmeet
  by_contra no
  apply no
  apply rest m h om p hs (fun j hj1 hj2 hmeet => hm ⟨j, hj1, hj2, hmeet⟩) _ low
  rintro ⟨hl, j, hj1, hj2, hr⟩
  have h1 := pay low hl
  have h2 := (chain_equiv om p low j hj1 hj2).mpr (pay low hr)
  exact no (iff_of_true h1 h2)

theorem reduction_chain : (∀ n, 0 < n → ReachesOne n) ↔ RemainingChain := by
  constructor
  · intro all m h om p _ _ _ _
    have hm : 0 < m := by obtain ⟨v, hv⟩ := om; omega
    have h1lt : 1 < 3 ^ h * m := by
      rcases h with _ | h
      · simpa using p
      · have h3 : 3 ≤ 3 ^ (h + 1) := Nat.le_self_pow (Nat.succ_ne_zero h) 3
        nlinarith
    have hpos : 0 < 3 ^ h * m - 1 := by omega
    have hpos1 : 0 < 3 ^ (h + 1) * m - 1 := by
      have : 3 ^ h * m ≤ 3 ^ (h + 1) * m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) (Nat.le_succ h))
      omega
    unfold Edge crest
    exact iff_of_true (all _ hpos) (all _ hpos1)
  · intro rest n hn
    have below (v : ℕ) : Below v := by
      induction v using Nat.strong_induction_on with
      | _ v ih =>
          intro m h om p lt
          exact close_chain rest m h om p (ih _ lt)
    have hlow : Below (2 ^ 133 * ((n + 1) / 2) + 1) :=
      below (2 ^ 133 * ((n + 1) / 2) + 1)
    exact interval hlow n hn (by omega)

/-! ### Part 2: Exponential Improvement for Delayed Families (`M ≥ 3 * h + 469`) -/

theorem firstStop_of_mod_512_eq_one {c : ℕ} (hc : c % 512 = 1) :
    firstStop c = 15 := by
  have hstep : ∀ i < 15, ¬ Stop (9 ^ i * c) := by
    intro i hi
    rw [stop_mod_512]
    have hmod : (9 ^ i * c) % 512 = (9 ^ i) % 512 := by
      rw [Nat.mul_mod, hc, mul_one, Nat.mod_mod]
    rw [hmod]
    unfold Stop
    interval_cases i <;> decide
  have h15 : Stop (9 ^ 15 * c) := by
    rw [stop_mod_512]
    have hmod : (9 ^ 15 * c) % 512 = 185 := by
      rw [Nat.mul_mod, hc, mul_one, Nat.mod_mod]; decide
    rw [hmod]
    unfold Stop
    decide
  have hlt : firstStop c < 16 := by
    by_contra hge
    exact firstStop_not_stop (c := c) (i := 15) (by omega) h15
  have hnotlt : ¬ firstStop c < 15 := fun h => hstep _ h (firstStop_stop c)
  omega

theorem fifteen_le_dist_of_mod_512_eq_one {c : ℕ} (hc : c % 512 = 1) :
    15 ≤ TriplingForwardPrice.dist c := by
  calc
    15 = firstStop c := (firstStop_of_mod_512_eq_one hc).symm
    _ ≤ TriplingForwardPrice.dist c := firstStop_le_dist c

theorem price_lower_of_mod_512_eq_one {m h : ℕ}
    (hc : (3 ^ h * m) % 512 = 1) :
    84825604096 * (2 ^ h * m) ≤ price m h := by
  have hd : 15 ≤ TriplingForwardPrice.dist (3 ^ h * m) := fifteen_le_dist_of_mod_512_eq_one hc
  unfold price
  dsimp only
  have h1 : 64 + 15 ≤ 64 + TriplingForwardPrice.dist (3 ^ h * m) := by omega
  have h2 : 4 ^ 15 ≤ 4 ^ TriplingForwardPrice.dist (3 ^ h * m) :=
    Nat.pow_le_pow_right (by decide) hd
  have h3 : (64 + 15) * 4 ^ 15 ≤
      (64 + TriplingForwardPrice.dist (3 ^ h * m)) * 4 ^ TriplingForwardPrice.dist (3 ^ h * m) :=
    Nat.mul_le_mul h1 h2
  rw [show (84825604096 : ℕ) = (64 + 15) * 4 ^ 15 by decide]
  exact Nat.mul_le_mul_right (2 ^ h * m) h3

private theorem shortcutStep_even' {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr h)]

private theorem shortcutStep_odd' {n : ℕ} (h : n % 2 = 1) :
    shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

private theorem shortcutStep_mul_two_pow (k m : ℕ) :
    shortcutStep^[k] (2 ^ k * m) = m := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply, pow_succ']
      have hmul : 2 * 2 ^ k * m = 2 * (2 ^ k * m) := by ring
      have hev : (2 * (2 ^ k * m)) % 2 = 0 := by omega
      rw [hmul, shortcutStep_even' hev, Nat.mul_div_right _ (by decide)]
      exact ih m

private theorem shortcutStep_two_add_step (k u : ℕ) :
    shortcutStep^[2] (2 + 2 ^ (k + 2) * u) = 2 + 2 ^ k * (3 * u) := by
  have hpow2 : 2 + 2 ^ (k + 2) * u = 2 * (1 + 2 ^ (k + 1) * u) := by
    rw [show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring]; ring
  have hev : (2 + 2 ^ (k + 2) * u) % 2 = 0 := by
    rw [hpow2]; omega
  have h1 : shortcutStep (2 + 2 ^ (k + 2) * u) = 1 + 2 ^ (k + 1) * u := by
    rw [shortcutStep_even' hev, hpow2, Nat.mul_div_right _ (by decide)]
  have hpow1 : 1 + 2 ^ (k + 1) * u = 2 * (2 ^ k * u) + 1 := by
    rw [show 2 ^ (k + 1) = 2 * 2 ^ k by ring]; ring
  have hodd : (1 + 2 ^ (k + 1) * u) % 2 = 1 := by
    rw [hpow1]; omega
  have h2 : shortcutStep (1 + 2 ^ (k + 1) * u) = 2 + 2 ^ k * (3 * u) := by
    have hnum : 3 * (1 + 2 ^ (k + 1) * u) + 1 = 2 * (2 + 2 ^ k * (3 * u)) := by
      rw [hpow1]; ring
    rw [shortcutStep_odd' hodd, hnum, Nat.mul_div_right _ (by decide)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [h1, h2]

private theorem shortcutStep_two_add_even (L u : ℕ) :
    shortcutStep^[2 * L] (2 + 2 ^ (2 * L) * u) = 2 + 3 ^ L * u := by
  induction L generalizing u with
  | zero => simp
  | succ L ih =>
      rw [show 2 * (L + 1) = (2 * L) + 2 by ring, Function.iterate_add_apply]
      rw [shortcutStep_two_add_step (2 * L) u, ih (3 * u)]
      rw [pow_succ']; ring

private theorem shortcutStep_two_add_odd (L u : ℕ) :
    shortcutStep^[2 * L + 1] (2 + 2 ^ (2 * L + 1) * u) = 1 + 3 ^ L * u := by
  have h2L : shortcutStep^[2 * L] (2 + 2 ^ (2 * L + 1) * u) = 2 + 3 ^ L * (2 * u) := by
    rw [show 2 ^ (2 * L + 1) * u = 2 ^ (2 * L) * (2 * u) by rw [pow_succ]; ring]
    exact shortcutStep_two_add_even L (2 * u)
  nth_rw 1 [show 2 * L + 1 = 1 + 2 * L by ring]
  rw [Function.iterate_add_apply, h2L]
  simp only [Function.iterate_one]
  have hev2 : 2 + 3 ^ L * (2 * u) = 2 * (1 + 3 ^ L * u) := by ring
  have hev : (2 + 3 ^ L * (2 * u)) % 2 = 0 := by rw [hev2]; omega
  rw [shortcutStep_even' hev, hev2, Nat.mul_div_right _ (by decide)]

private theorem exp_ineq_step_r {h M : ℕ}
    (base : 2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1)) < 84825604096 * 2 ^ (h + M)) :
    2 ^ 132 * 3 ^ h * (3 + 3 ^ ((M + 2) / 2 + 1)) < 84825604096 * 2 ^ (h + (M + 2)) := by
  have hdiv : (M + 2) / 2 + 1 = (M / 2 + 1) + 1 := by omega
  rw [hdiv, pow_succ]
  have hle : 2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1) * 3) ≤
      3 * (2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1))) := by
    calc
      2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1) * 3)
          ≤ 2 ^ 132 * 3 ^ h * (3 * (3 + 3 ^ (M / 2 + 1))) := by
              apply Nat.mul_le_mul_left
              omega
      _ = 3 * (2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1))) := by ring
  calc
    2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1) * 3)
        ≤ 3 * (2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1))) := hle
    _ < 3 * (84825604096 * 2 ^ (h + M)) := Nat.mul_lt_mul_of_pos_left base (by decide)
    _ ≤ 4 * (84825604096 * 2 ^ (h + M)) := by omega
    _ = 84825604096 * 2 ^ (h + (M + 2)) := by
        rw [show h + (M + 2) = (h + M) + 2 by ring, pow_add]
        ring

private theorem exp_ineq_step_h {h r : ℕ}
    (base : 2 ^ 132 * 3 ^ h * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1)) <
        84825604096 * 2 ^ (h + (3 * h + 469 + r))) :
    2 ^ 132 * 3 ^ (h + 2) * (3 + 3 ^ ((3 * (h + 2) + 469 + r) / 2 + 1)) <
        84825604096 * 2 ^ ((h + 2) + (3 * (h + 2) + 469 + r)) := by
  have hdiv : (3 * (h + 2) + 469 + r) / 2 + 1 = ((3 * h + 469 + r) / 2 + 1) + 3 := by omega
  have hexp : (h + 2) + (3 * (h + 2) + 469 + r) = (h + (3 * h + 469 + r)) + 8 := by ring
  rw [hdiv, pow_add 3 h 2, pow_add 3 ((3 * h + 469 + r) / 2 + 1) 3]
  have h243 : 2 ^ 132 * (3 ^ h * 3 ^ 2) * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1) * 3 ^ 3) ≤
      243 * (2 ^ 132 * 3 ^ h * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1))) := by
    rw [show (3 ^ 2 : ℕ) = 9 by decide, show (3 ^ 3 : ℕ) = 27 by decide]
    have h927 : (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1) * 27) ≤
        27 * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1)) := by omega
    calc
      2 ^ 132 * (3 ^ h * 9) * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1) * 27)
          ≤ 2 ^ 132 * (3 ^ h * 9) * (27 * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1))) :=
              Nat.mul_le_mul_left _ h927
      _ = 243 * (2 ^ 132 * 3 ^ h * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1))) := by ring
  calc
    2 ^ 132 * (3 ^ h * 3 ^ 2) * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1) * 3 ^ 3)
        ≤ 243 * (2 ^ 132 * 3 ^ h * (3 + 3 ^ ((3 * h + 469 + r) / 2 + 1))) := h243
    _ < 243 * (84825604096 * 2 ^ (h + (3 * h + 469 + r))) :=
          Nat.mul_lt_mul_of_pos_left base (by decide)
    _ ≤ 256 * (84825604096 * 2 ^ (h + (3 * h + 469 + r))) := by omega
    _ = 84825604096 * 2 ^ ((h + 2) + (3 * (h + 2) + 469 + r)) := by
        rw [hexp, pow_add 2 (h + (3 * h + 469 + r)) 8, show (2 ^ 8 : ℕ) = 256 by decide]
        ac_rfl

private theorem exp_ineq_all (h M : ℕ) (hM : 3 * h + 469 ≤ M) :
    2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1)) < 84825604096 * 2 ^ (h + M) := by
  obtain ⟨r, rfl⟩ : ∃ r, M = 3 * h + 469 + r := ⟨M - (3 * h + 469), by omega⟩
  clear hM
  induction r using Nat.twoStepInduction generalizing h with
  | zero =>
      induction h using Nat.twoStepInduction with
      | zero =>
          rw [show (0 + (3 * 0 + 469 + 0) : ℕ) = 200 * 2 + 69 by decide,
            show ((3 * 0 + 469 + 0) / 2 + 1 : ℕ) = 235 by decide]
          rw [pow_add, pow_mul]
          decide
      | one =>
          rw [show (1 + (3 * 1 + 469 + 0) : ℕ) = 200 * 2 + 73 by decide,
            show ((3 * 1 + 469 + 0) / 2 + 1 : ℕ) = 237 by decide]
          rw [pow_add, pow_mul]
          decide
      | more h ih _ => exact exp_ineq_step_h ih
  | one =>
      induction h using Nat.twoStepInduction with
      | zero =>
          rw [show (0 + (3 * 0 + 469 + 1) : ℕ) = 200 * 2 + 70 by decide,
            show ((3 * 0 + 469 + 1) / 2 + 1 : ℕ) = 236 by decide]
          rw [pow_add, pow_mul]
          decide
      | one =>
          rw [show (1 + (3 * 1 + 469 + 1) : ℕ) = 200 * 2 + 74 by decide,
            show ((3 * 1 + 469 + 1) / 2 + 1 : ℕ) = 237 by decide]
          rw [pow_add, pow_mul]
          decide
      | more h ih _ => exact exp_ineq_step_h ih
  | more r ih _ =>
      rw [show 3 * h + 469 + (r + 2) = (3 * h + 469 + r) + 2 by ring]
      exact exp_ineq_step_r (ih h)

private theorem q_scale_ineq {h M q : ℕ} (hM : 3 * h + 469 ≤ M) (hq : 0 < q) :
    2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1) * q) < 84825604096 * 2 ^ (h + M) * q := by
  have h1 : 3 + 3 ^ (M / 2 + 1) * q ≤ (3 + 3 ^ (M / 2 + 1)) * q := by
    have h3 : 3 ≤ 3 * q := Nat.le_mul_of_pos_right 3 hq
    nlinarith
  have hbase := exp_ineq_all h M hM
  calc
    2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1) * q)
        ≤ 2 ^ 132 * 3 ^ h * ((3 + 3 ^ (M / 2 + 1)) * q) := Nat.mul_le_mul_left _ h1
    _ = (2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1))) * q := by ring
    _ < (84825604096 * 2 ^ (h + M)) * q := Nat.mul_lt_mul_of_pos_right hbase hq
    _ = 84825604096 * 2 ^ (h + M) * q := by ring

theorem deep_forward {m h M q : ℕ} (_om : Odd m) (_p : 1 < 2 ^ h * m)
    (hq : 0 < q) (hM : 3 * h + 469 ≤ M) (heq : 3 ^ h * m = 1 + 2 ^ M * q)
    (low : Below (price m h)) :
    Edge m h := by
  have hmod512 : (3 ^ h * m) % 512 = 1 := by
    have hdvd : 512 ∣ 2 ^ M * q :=
      dvd_mul_of_dvd_left (by change 2 ^ 9 ∣ 2 ^ M; exact Nat.pow_dvd_pow 2 (by omega)) q
    obtain ⟨u, hu⟩ := hdvd
    rw [heq, hu, show (1 + 512 * u) % 512 = 1 by omega]
  have hprice := price_lower_of_mod_512_eq_one hmod512
  have h3p : 0 < 3 ^ h := by positivity
  have hfunded_lo : Funded (price m h) (crest m h) := by
    refine ⟨q, hq, ?_, ⟨M, 0, ?_⟩⟩
    · have hlt : 2 ^ 133 * ((q + 1) / 2) * 3 ^ h < 84825604096 * 2 ^ h * (3 ^ h * m) := by
        have hq2 : (q + 1) / 2 ≤ q := by omega
        have hq3 : 2 ^ 133 * ((q + 1) / 2) * 3 ^ h ≤ 2 ^ 133 * 3 ^ h * q := by
          calc
            2 ^ 133 * ((q + 1) / 2) * 3 ^ h = 2 ^ 133 * 3 ^ h * ((q + 1) / 2) := by ring
            _ ≤ 2 ^ 133 * 3 ^ h * q := Nat.mul_le_mul_left _ hq2
        have hb : 2 ^ 133 * 3 ^ h < 84825604096 * 2 ^ (h + M) := by
          have hbig := exp_ineq_all h M hM
          have hpow : 3 ≤ 3 ^ (M / 2 + 1) := by
            have : 1 ≤ M / 2 + 1 := by omega
            calc (3 : ℕ) = 3 ^ 1 := by decide
              _ ≤ 3 ^ (M / 2 + 1) := Nat.pow_le_pow_right (by decide) this
          have hmul : 2 ^ 133 * 3 ^ h ≤ 2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1)) := by
            have h6 : 2 ≤ 3 + 3 ^ (M / 2 + 1) := by omega
            calc
              2 ^ 133 * 3 ^ h = 2 ^ 132 * 3 ^ h * 2 := by rw [pow_succ']; ring
              _ ≤ 2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1)) := Nat.mul_le_mul_left _ h6
          exact lt_of_le_of_lt hmul hbig
        calc
          2 ^ 133 * ((q + 1) / 2) * 3 ^ h ≤ 2 ^ 133 * 3 ^ h * q := hq3
          _ < (84825604096 * 2 ^ (h + M)) * q := Nat.mul_lt_mul_of_pos_right hb hq
          _ = 84825604096 * 2 ^ h * (2 ^ M * q) := by rw [pow_add]; ring
          _ < 84825604096 * 2 ^ h * (1 + 2 ^ M * q) := by
              apply Nat.mul_lt_mul_of_pos_left (by omega)
              positivity
          _ = 84825604096 * 2 ^ h * (3 ^ h * m) := by rw [heq]
      have hmul : 2 ^ 133 * ((q + 1) / 2) * 3 ^ h < price m h * 3 ^ h := by
        calc
          2 ^ 133 * ((q + 1) / 2) * 3 ^ h < 84825604096 * 2 ^ h * (3 ^ h * m) := hlt
          _ = (84825604096 * (2 ^ h * m)) * 3 ^ h := by ring
          _ ≤ price m h * 3 ^ h := Nat.mul_le_mul_right _ hprice
      exact Nat.lt_of_mul_lt_mul_right hmul
    · unfold crest
      rw [heq, show 1 + 2 ^ M * q - 1 = 2 ^ M * q by omega]
      exact shortcutStep_mul_two_pow M q
  have hfunded_hi : Funded (price m h) (crest m (h + 1)) := by
    have hcrest1 : crest m (h + 1) = 2 + 2 ^ M * (3 * q) := by
      unfold crest
      rw [pow_succ, show 3 ^ h * 3 * m = 3 * (3 ^ h * m) by ring, heq]
      have hlin : 3 * (1 + 2 ^ M * q) = 3 + 2 ^ M * (3 * q) := by ring
      rw [hlin]
      omega
    rcases Nat.even_or_odd M with ⟨L, hL⟩ | ⟨L, hL⟩
    · have hML : M = 2 * L := by omega
      have hdivL : L = M / 2 := by omega
      set y := 2 + 3 ^ L * (3 * q)
      refine ⟨y, by positivity, ?_, ⟨M, 0, ?_⟩⟩
      · have hy : (y + 1) / 2 ≤ (3 + 3 ^ (M / 2 + 1) * q) / 2 := by
          have hy_eq : y + 1 = 3 + 3 ^ (M / 2 + 1) * q := by
            dsimp [y]
            rw [hdivL, pow_succ']
            ring
          rw [hy_eq]
        have hlt1 : 2 ^ 133 * ((y + 1) / 2) ≤ 2 ^ 132 * (3 + 3 ^ (M / 2 + 1) * q) := by
          calc
            2 ^ 133 * ((y + 1) / 2) ≤ 2 ^ 133 * ((3 + 3 ^ (M / 2 + 1) * q) / 2) :=
                Nat.mul_le_mul_left _ hy
            _ = 2 ^ 132 * (2 * ((3 + 3 ^ (M / 2 + 1) * q) / 2)) := by
                rw [show (133 : ℕ) = 132 + 1 by decide, pow_add, pow_one]; ring
            _ ≤ 2 ^ 132 * (3 + 3 ^ (M / 2 + 1) * q) :=
                Nat.mul_le_mul_left _ (Nat.mul_div_le _ 2)
        have hqscale := q_scale_ineq hM hq
        have hlt2 : 2 ^ 133 * ((y + 1) / 2) * 3 ^ h < 84825604096 * 2 ^ h * (3 ^ h * m) := by
          calc
            2 ^ 133 * ((y + 1) / 2) * 3 ^ h
                ≤ 2 ^ 132 * (3 + 3 ^ (M / 2 + 1) * q) * 3 ^ h := Nat.mul_le_mul_right _ hlt1
            _ = 2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1) * q) := by ring
            _ < 84825604096 * 2 ^ (h + M) * q := hqscale
            _ = 84825604096 * 2 ^ h * (2 ^ M * q) := by rw [pow_add]; ring
            _ < 84825604096 * 2 ^ h * (1 + 2 ^ M * q) := by
                apply Nat.mul_lt_mul_of_pos_left (by omega)
                positivity
            _ = 84825604096 * 2 ^ h * (3 ^ h * m) := by rw [heq]
        have hmul : 2 ^ 133 * ((y + 1) / 2) * 3 ^ h < price m h * 3 ^ h := by
          calc
            2 ^ 133 * ((y + 1) / 2) * 3 ^ h < 84825604096 * 2 ^ h * (3 ^ h * m) := hlt2
            _ = (84825604096 * (2 ^ h * m)) * 3 ^ h := by ring
            _ ≤ price m h * 3 ^ h := Nat.mul_le_mul_right _ hprice
        exact Nat.lt_of_mul_lt_mul_right hmul
      · rw [hcrest1, hML]
        exact shortcutStep_two_add_even L (3 * q)
    · have hML : M = 2 * L + 1 := by omega
      have hdivL : L = M / 2 := by omega
      set y := 1 + 3 ^ L * (3 * q)
      refine ⟨y, by positivity, ?_, ⟨M, 0, ?_⟩⟩
      · have hy : (y + 1) / 2 ≤ (3 + 3 ^ (M / 2 + 1) * q) / 2 := by
          have hy_le : y + 1 ≤ 3 + 3 ^ (M / 2 + 1) * q := by
            dsimp [y]
            rw [hdivL, pow_succ]
            ring_nf; omega
          exact Nat.div_le_div_right hy_le
        have hlt1 : 2 ^ 133 * ((y + 1) / 2) ≤ 2 ^ 132 * (3 + 3 ^ (M / 2 + 1) * q) := by
          calc
            2 ^ 133 * ((y + 1) / 2) ≤ 2 ^ 133 * ((3 + 3 ^ (M / 2 + 1) * q) / 2) :=
                Nat.mul_le_mul_left _ hy
            _ = 2 ^ 132 * (2 * ((3 + 3 ^ (M / 2 + 1) * q) / 2)) := by
                rw [show (133 : ℕ) = 132 + 1 by decide, pow_add, pow_one]; ring
            _ ≤ 2 ^ 132 * (3 + 3 ^ (M / 2 + 1) * q) :=
                Nat.mul_le_mul_left _ (Nat.mul_div_le _ 2)
        have hqscale := q_scale_ineq hM hq
        have hlt2 : 2 ^ 133 * ((y + 1) / 2) * 3 ^ h < 84825604096 * 2 ^ h * (3 ^ h * m) := by
          calc
            2 ^ 133 * ((y + 1) / 2) * 3 ^ h
                ≤ 2 ^ 132 * (3 + 3 ^ (M / 2 + 1) * q) * 3 ^ h := Nat.mul_le_mul_right _ hlt1
            _ = 2 ^ 132 * 3 ^ h * (3 + 3 ^ (M / 2 + 1) * q) := by ring
            _ < 84825604096 * 2 ^ (h + M) * q := hqscale
            _ = 84825604096 * 2 ^ h * (2 ^ M * q) := by rw [pow_add]; ring
            _ < 84825604096 * 2 ^ h * (1 + 2 ^ M * q) := by
                apply Nat.mul_lt_mul_of_pos_left (by omega)
                positivity
            _ = 84825604096 * 2 ^ h * (3 ^ h * m) := by rw [heq]
        have hmul : 2 ^ 133 * ((y + 1) / 2) * 3 ^ h < price m h * 3 ^ h := by
          calc
            2 ^ 133 * ((y + 1) / 2) * 3 ^ h < 84825604096 * 2 ^ h * (3 ^ h * m) := hlt2
            _ = (84825604096 * (2 ^ h * m)) * 3 ^ h := by ring
            _ ≤ price m h * 3 ^ h := Nat.mul_le_mul_right _ hprice
        exact Nat.lt_of_mul_lt_mul_right hmul
      · rw [hcrest1, hML]
        exact shortcutStep_two_add_odd L (3 * q)
  exact iff_of_true (pay low hfunded_lo) (pay low hfunded_hi)

/-! ### Part 3: Parametric Forward-Price Architecture -/

/-- A decidable stopping scheme covering all odd residue classes within `< boundD` steps of `* 9`,
and discharging `Meet (c - 1) (3 * c - 1)` whenever `stop c` holds (or `c % 4 ≠ 1`). -/
structure ForwardStopScheme where
  stop : ℕ → Prop
  decStop : DecidablePred stop
  boundD : ℕ
  boundD_pos : 0 < boundD
  cover : ∀ c, ∃ i < boundD, stop (9 ^ i * c)
  non_one_mod_four : ∀ c, c % 4 ≠ 1 → stop c
  stopped : ∀ {c : ℕ}, Odd c → stop c → Meet (c - 1) (3 * c - 1)

namespace ForwardStopScheme

def distAux (S : ForwardStopScheme) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => @ite _ (S.stop c) (S.decStop c) 0 (S.distAux (9 * c) k + 1)

def dist (S : ForwardStopScheme) (c : ℕ) : ℕ :=
  S.distAux c S.boundD

private theorem distAux_lt {S : ForwardStopScheme} {c k : ℕ}
    (h : ∃ i < k, S.stop (9 ^ i * c)) :
    S.distAux c k < k := by
  induction k generalizing c with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ k ih =>
      unfold distAux
      by_cases hs : S.stop c
      · simp only [hs, ↓reduceIte]; exact Nat.pos_of_ne_zero (by omega)
      · simp only [hs, ↓reduceIte]
        have h9 : ∃ i < k, S.stop (9 ^ i * (9 * c)) := by
          obtain ⟨i, hi, hsi⟩ := h
          rcases i with _ | i
          · exact absurd (by simpa using hsi) hs
          · refine ⟨i, by omega, ?_⟩
            rwa [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring] at hsi
        exact Nat.succ_lt_succ (ih h9)

private theorem distAux_eq_of_le {S : ForwardStopScheme} {c k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : ∃ i < k₁, S.stop (9 ^ i * c)) :
    S.distAux c k₁ = S.distAux c k₂ := by
  induction k₁ generalizing c k₂ with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ k₁ ih =>
      obtain ⟨d, rfl⟩ : ∃ d, k₂ = d + 1 := ⟨k₂ - 1, by omega⟩
      unfold distAux
      by_cases hs : S.stop c
      · simp only [hs, ↓reduceIte]
      · simp only [hs, ↓reduceIte]
        have h9 : ∃ i < k₁, S.stop (9 ^ i * (9 * c)) := by
          obtain ⟨i, hi, hsi⟩ := h
          rcases i with _ | i
          · exact absurd (by simpa using hsi) hs
          · refine ⟨i, by omega, ?_⟩
            rwa [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring] at hsi
        rw [ih (k₂ := d) (by omega) h9]

theorem bound (S : ForwardStopScheme) (c : ℕ) : S.dist c < S.boundD :=
  S.distAux_lt (S.cover c)

theorem shift (S : ForwardStopScheme) {c : ℕ} (hn : ¬ S.stop c) :
    S.dist c = S.dist (9 * c) + 1 := by
  have hcov : ∃ i < S.boundD, S.stop (9 ^ i * c) := S.cover c
  obtain ⟨m, hm⟩ : ∃ m, S.boundD = m + 1 := ⟨S.boundD - 1, by have := S.boundD_pos; omega⟩
  have h9 : ∃ i < m, S.stop (9 ^ i * (9 * c)) := by
    obtain ⟨i, hi, hsi⟩ := hcov
    rcases i with _ | i
    · exact absurd (by simpa using hsi) hn
    · refine ⟨i, by omega, ?_⟩
      rwa [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring] at hsi
  unfold dist
  conv_lhs => rw [hm, distAux]
  simp only [hn, ↓reduceIte]
  rw [S.distAux_eq_of_le (show m ≤ S.boundD by omega) h9]

private theorem distAux_spec {S : ForwardStopScheme} {c k : ℕ}
    (h : ∃ i < k, S.stop (9 ^ i * c)) :
    S.stop (9 ^ (S.distAux c k) * c) ∧ ∀ i < S.distAux c k, ¬ S.stop (9 ^ i * c) := by
  induction k generalizing c with
  | zero => obtain ⟨i, hi, _⟩ := h; omega
  | succ k ih =>
      unfold distAux
      by_cases hs : S.stop c
      · simp only [hs, ↓reduceIte]
        exact ⟨by simpa using hs, fun i hi => by omega⟩
      · simp only [hs, ↓reduceIte]
        have h9 : ∃ i < k, S.stop (9 ^ i * (9 * c)) := by
          obtain ⟨i, hi, hsi⟩ := h
          rcases i with _ | i
          · exact absurd (by simpa using hsi) hs
          · refine ⟨i, by omega, ?_⟩
            rwa [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring] at hsi
        obtain ⟨hs9, hmin9⟩ := ih h9
        refine ⟨?_, ?_⟩
        · rwa [show 9 ^ (S.distAux (9 * c) k + 1) * c =
            9 ^ (S.distAux (9 * c) k) * (9 * c) by ring]
        · intro i hi
          rcases i with _ | i
          · simpa using hs
          · rw [show 9 ^ (i + 1) * c = 9 ^ i * (9 * c) by ring]
            exact hmin9 i (by omega)

theorem stop_at_dist (S : ForwardStopScheme) (c : ℕ) : S.stop (9 ^ S.dist c * c) :=
  (S.distAux_spec (S.cover c)).1

theorem not_stop_lt_dist (S : ForwardStopScheme) {c i : ℕ} (hi : i < S.dist c) :
    ¬ S.stop (9 ^ i * c) :=
  (S.distAux_spec (S.cover c)).2 i hi

def upperFactor (S : ForwardStopScheme) : ℕ :=
  S.boundD * 4 ^ (S.boundD - 1)

theorem upperFactor_pos (S : ForwardStopScheme) : 0 < S.upperFactor := by
  unfold upperFactor
  have := S.boundD_pos
  positivity

def price (S : ForwardStopScheme) (m h : ℕ) : ℕ :=
  let d := S.dist (3 ^ h * m)
  (1 + d) * 4 ^ d * (2 ^ h * m)

theorem budget (S : ForwardStopScheme) (m h : ℕ) :
    2 ^ h * m ≤ S.price m h ∧ S.price m h ≤ S.upperFactor * (2 ^ h * m) := by
  unfold price upperFactor
  dsimp only
  have hd : S.dist (3 ^ h * m) ≤ S.boundD - 1 := by
    have := S.bound (3 ^ h * m)
    omega
  constructor
  · have h1 : 1 ≤ (1 + S.dist (3 ^ h * m)) * 4 ^ (S.dist (3 ^ h * m)) := by
      have h1pos : 0 < (1 + S.dist (3 ^ h * m)) * 4 ^ (S.dist (3 ^ h * m)) := by positivity
      omega
    exact Nat.le_mul_of_pos_left _ h1
  · have hb : S.dist (3 ^ h * m) < S.boundD := S.bound (3 ^ h * m)
    have h1 : 1 + S.dist (3 ^ h * m) ≤ S.boundD := by omega
    have h2 : 4 ^ S.dist (3 ^ h * m) ≤ 4 ^ (S.boundD - 1) :=
      Nat.pow_le_pow_right (by decide) hd
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)

theorem cheaper (S : ForwardStopScheme) {m h : ℕ} (mp : 0 < m)
    (hn : ¬ S.stop (3 ^ h * m)) : S.price m (h + 2) < S.price m h := by
  unfold price
  have hpow3 : 3 ^ (h + 2) * m = 9 * (3 ^ h * m) := by rw [pow_add]; ring
  have hpow2 : 2 ^ (h + 2) * m = 4 * (2 ^ h * m) := by rw [pow_add]; ring
  rw [hpow3, hpow2]
  have hs : S.dist (3 ^ h * m) = S.dist (9 * (3 ^ h * m)) + 1 := S.shift hn
  dsimp only
  rw [hs]
  set d := S.dist (9 * (3 ^ h * m))
  have hmul : (1 + d) * 4 ^ d * (4 * (2 ^ h * m)) = (1 + d) * 4 ^ (d + 1) * (2 ^ h * m) := by
    rw [pow_succ]; ring
  rw [hmul]
  have hpos : 0 < 4 ^ (d + 1) * (2 ^ h * m) := by positivity
  have hlt : 1 + d < 1 + (d + 1) := by omega
  calc
    (1 + d) * 4 ^ (d + 1) * (2 ^ h * m)
        = (1 + d) * (4 ^ (d + 1) * (2 ^ h * m)) := by ring
    _ < (1 + (d + 1)) * (4 ^ (d + 1) * (2 ^ h * m)) := Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = (1 + (d + 1)) * 4 ^ (d + 1) * (2 ^ h * m) := by ring

def Below (S : ForwardStopScheme) (v : ℕ) : Prop :=
  ∀ m h, Odd m → 1 < 2 ^ h * m → S.price m h < v → Edge m h

theorem interval (S : ForwardStopScheme) {v : ℕ} (low : S.Below v) (n : ℕ) (p : 0 < n)
    (cash : S.upperFactor * ((n + 1) / 2) < v) : ReachesOne n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      by_cases small : n = 1
      · subst n; exact (reachesOne_iff_shortcut _).mpr ⟨0, rfl⟩
      by_cases ev : Even n
      · apply (reachesOne_shortcut_invariant _).mpr
        rw [shortcutStep, ite_eq_left ev]
        exact ih (n / 2) (by omega) (by omega) (by
          have : (n / 2 + 1) / 2 ≤ (n + 1) / 2 := by omega
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) cash)
      rw [Nat.even_iff] at ev
      let u := (n + 1) / 2
      have u1 : 1 < u := by dsimp [u]; omega
      have en : n + 1 = 2 * u := by dsimp [u]; omega
      obtain ⟨a, m, om, e⟩ := Nat.exists_eq_two_pow_mul_odd (show u ≠ 0 by omega)
      have mp : 0 < m := by obtain ⟨z, hz⟩ := om; omega
      have cmp : Edge m a := low m a om (by dsimp [u] at e; omega) (by
        have hb := (S.budget m a).2
        dsimp [u] at e
        rw [← e] at hb
        exact lt_of_le_of_lt hb cash)
      have f (d : ℕ) : ReachesOne (2 ^ d * m - 1) ↔ ReachesOne (crest m d) := by
        have link := label_iterate reachesOne_shortcut_invariant d (2 ^ d * m - 1)
        rw [ForwardFreeHalving.iterate_pow_two _ _ mp] at link
        exact link
      have eq : n = 2 ^ (a + 1) * m - 1 := by
        rw [pow_succ, show 2 ^ a * 2 * m = 2 * (2 ^ a * m) by ring]; omega
      rw [eq]
      have ha1_le : (2 ^ (a + 1) * m - 1 + 1) / 2 = 2 ^ a * m := by
        have hmpos : 0 < 2 ^ (a + 1) * m := by positivity
        have h2a : 2 ^ (a + 1) * m - 1 + 1 = 2 * (2 ^ a * m) := by
          have : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by rw [pow_succ]; ring
          omega
        rw [h2a]
        exact Nat.mul_div_right _ (by decide)
      have hsub_le : (2 ^ a * m - 1 + 1) / 2 ≤ (n + 1) / 2 := by
        have hma : 0 < 2 ^ a * m := by positivity
        have : 2 ^ a * m - 1 < 2 ^ a * m := by omega
        have : (2 ^ a * m - 1 + 1) / 2 ≤ 2 ^ a * m := by omega
        omega
      have hprev : ReachesOne (2 ^ a * m - 1) :=
        ih (2 ^ a * m - 1) (by omega) (by
          have : 1 < 2 ^ a * m := by dsimp [u] at e; omega
          omega) (lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub_le) cash)
      exact (f _).mpr (cmp.mp ((f a).mp hprev))

def Funded (S : ForwardStopScheme) (v x : ℕ) : Prop :=
  ∃ y, 0 < y ∧ S.upperFactor * ((y + 1) / 2) < v ∧ Meet x y

theorem pay (S : ForwardStopScheme) {v x : ℕ} (low : S.Below v) (f : S.Funded v x) :
    ReachesOne x := by
  obtain ⟨y, p, b, e⟩ := f
  exact (reach_of_meet e).mpr (S.interval low _ p b)

theorem chain_equiv (S : ForwardStopScheme) {m h : ℕ} (om : Odd m) (p : 1 < 2 ^ h * m)
    (low : S.Below (S.price m h)) :
    ∀ j, 1 ≤ j → j ≤ 2 * S.dist (3 ^ h * m) + 1 →
      (ReachesOne (crest m (h + 1)) ↔ ReachesOne (crest m (h + j))) := by
  have mp : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hnostop : ∀ i < S.dist (3 ^ h * m), ¬ S.stop (3 ^ (h + 2 * i) * m) := by
    intro i hi
    rw [three_pow_add_two_mul]
    exact S.not_stop_lt_dist hi
  have hprice_lt : ∀ r, 1 ≤ r → r ≤ S.dist (3 ^ h * m) →
      S.price m (h + 2 * r) < S.price m h := by
    intro r hr1 hrK
    induction r with
    | zero => omega
    | succ r ih =>
        have hn := hnostop r (by omega)
        have hstep : S.price m (h + 2 * r + 2) < S.price m (h + 2 * r) := S.cheaper mp hn
        rw [show h + 2 * (r + 1) = h + 2 * r + 2 by omega]
        rcases eq_or_lt_of_le (show 0 ≤ r by omega) with rfl | hrpos
        · simpa using hstep
        · exact hstep.trans (ih (by omega) (by omega))
  have heven : ∀ r, 1 ≤ r → r ≤ S.dist (3 ^ h * m) → Edge m (h + 2 * r) := by
    intro r hr1 hrK
    have hp1 : 1 < 2 ^ (h + 2 * r) * m := by
      have hpow : 2 ^ h ≤ 2 ^ (h + 2 * r) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le p (Nat.mul_le_mul_right m hpow)
    exact low m (h + 2 * r) om hp1 (hprice_lt r hr1 hrK)
  have hodd : ∀ i, i < S.dist (3 ^ h * m) → Edge m (h + 2 * i + 1) := by
    intro i hi
    have hn := hnostop i hi
    have h4 : (3 ^ (h + 2 * i) * m) % 4 = 1 := by
      by_contra hne
      exact hn (S.non_one_mod_four _ hne)
    have h4odd : (3 ^ (h + 2 * i + 1) * m) % 4 ≠ 1 := by
      rw [pow_succ, show 3 ^ (h + 2 * i) * 3 * m = 3 * (3 ^ (h + 2 * i) * m) by ring]
      rw [Nat.mul_mod, h4]
      decide
    have hs : S.stop (3 ^ (h + 2 * i + 1) * m) := S.non_one_mod_four _ h4odd
    have oc : Odd (3 ^ (h + 2 * i + 1) * m) := ((by decide : Odd (3 : ℕ)).pow).mul om
    apply reach_of_meet
    rw [show crest m (h + 2 * i + 1 + 1) = 3 * (3 ^ (h + 2 * i + 1) * m) - 1 by
      unfold crest; rw [pow_succ]; ring_nf]
    exact S.stopped oc hs
  have hadj : ∀ s, 1 ≤ s → s ≤ 2 * S.dist (3 ^ h * m) → Edge m (h + s) := by
    intro s hs1 hs2K
    rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨i, hi⟩
    · rw [show s = 2 * r by omega]; exact heven r (by omega) (by omega)
    · rw [show h + s = (h + 2 * i) + 1 by omega]; exact hodd i (by omega)
  intro j hj1 hj2K
  obtain ⟨t, rfl⟩ : ∃ t, j = 1 + t := ⟨j - 1, by omega⟩
  induction t with
  | zero => exact Iff.rfl
  | succ t ih =>
      have hprev := ih (by omega) (by omega)
      have hedge : Edge m (h + (1 + t)) := hadj (1 + t) (by omega) (by omega)
      unfold Edge at hedge
      rw [show h + (1 + (t + 1)) = (h + (1 + t)) + 1 by omega]
      exact hprev.trans hedge

def Remaining (S : ForwardStopScheme) : Prop :=
  ∀ m h, Odd m → 1 < 2 ^ h * m → ¬ S.stop (3 ^ h * m) →
    (∀ j, 1 ≤ j → j ≤ 2 * S.dist (3 ^ h * m) + 1 →
      ¬ Meet (crest m h) (crest m (h + j))) →
    ¬ (S.Funded (S.price m h) (crest m h) ∧
        ∃ j, 1 ≤ j ∧ j ≤ 2 * S.dist (3 ^ h * m) + 1 ∧
          S.Funded (S.price m h) (crest m (h + j))) →
    S.Below (S.price m h) → Edge m h

theorem close (S : ForwardStopScheme) (rest : S.Remaining) (m h : ℕ)
    (om : Odd m) (p : 1 < 2 ^ h * m) (low : S.Below (S.price m h)) : Edge m h := by
  by_cases hs : S.stop (3 ^ h * m)
  · have oc : Odd (3 ^ h * m) := ((by decide : Odd (3 : ℕ)).pow).mul om
    apply reach_of_meet
    rw [show crest m (h + 1) = 3 * (3 ^ h * m) - 1 by
      unfold crest; rw [pow_succ]; ring_nf]
    exact S.stopped oc hs
  by_cases hm : ∃ j, 1 ≤ j ∧ j ≤ 2 * S.dist (3 ^ h * m) + 1 ∧
      Meet (crest m h) (crest m (h + j))
  · obtain ⟨j, hj1, hj2, hmeet⟩ := hm
    exact (reach_of_meet hmeet).trans (S.chain_equiv om p low j hj1 hj2).symm
  by_contra no
  apply no
  apply rest m h om p hs (fun j hj1 hj2 hmeet => hm ⟨j, hj1, hj2, hmeet⟩) _ low
  rintro ⟨hl, j, hj1, hj2, hr⟩
  exact no (iff_of_true (S.pay low hl) ((S.chain_equiv om p low j hj1 hj2).mpr (S.pay low hr)))

theorem reduction (S : ForwardStopScheme) :
    (∀ n, 0 < n → ReachesOne n) ↔ S.Remaining := by
  constructor
  · intro all m h om p _ _ _ _
    have hm : 0 < m := by obtain ⟨v, hv⟩ := om; omega
    have h1lt : 1 < 3 ^ h * m := by
      rcases h with _ | h
      · simpa using p
      · have h3 : 3 ≤ 3 ^ (h + 1) := Nat.le_self_pow (Nat.succ_ne_zero h) 3
        nlinarith
    have hpos : 0 < 3 ^ h * m - 1 := by omega
    have hpos1 : 0 < 3 ^ (h + 1) * m - 1 := by
      have : 3 ^ h * m ≤ 3 ^ (h + 1) * m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) (Nat.le_succ h))
      omega
    unfold Edge crest
    exact iff_of_true (all _ hpos) (all _ hpos1)
  · intro rest n hn
    have below (v : ℕ) : S.Below v := by
      induction v using Nat.strong_induction_on with
      | _ v ih =>
          intro m h om p lt
          exact S.close rest m h om p (ih _ lt)
    have hpos := S.upperFactor_pos
    exact S.interval (below (S.upperFactor * ((n + 1) / 2) + 1)) n hn (by omega)

end ForwardStopScheme

#print axioms chain_equiv
#print axioms edge_of_meet_chain
#print axioms reduction_chain
#print axioms firstStop_of_mod_512_eq_one
#print axioms deep_forward
#print axioms ForwardStopScheme.reduction

end CollatzConjecture.TriplingForwardChain
