import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneAdjacentDescent

namespace CollatzConjecture

open Function

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem adjacentTerminalLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (he : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hp _)

private theorem adjacentTerminalWord (a s z r clock k : ℕ) (hs : 2 ^ clock ∣ s)
    (hz : shortcutStep^[clock] a = z) (hr : shortcutSlope clock a * (s / 2 ^ clock) = r) :
    shortcutStep^[clock] (a + s * k) = z + r * k := by
  have he : 2 ^ clock * (s / 2 ^ clock) * k = s * k := by rw [Nat.mul_div_cancel' hs]
  rw [← he, mul_assoc, shortcutIterate_add_pow, hz, ← mul_assoc, hr]

def triplingAdjacentInitialTerminalBase (k : ℕ) : ℕ := 154 + 324 * k

def triplingAdjacentInitialTerminalHelper (k : ℕ) : ℕ := 550 + 1152 * k

def triplingAdjacentContractedTerminalBase (k : ℕ) : ℕ := 3070 + 4608 * k

def triplingAdjacentContractedTerminalSecond (k : ℕ) : ℕ := 36838 + 55296 * k

def triplingAdjacentContractedTerminalThird (k : ℕ) : ℕ := 43668 + 65536 * k

/-- The two arms of a single comparison join the initial adjacent pair at
ordinary clocks five and seven. -/
theorem triplingAdjacentInitialTerminal_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k : ℕ}
    (hprice : W (triplingAdjacentInitialTerminalHelper k) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingAdjacentInitialTerminalBase k) ↔ P (triplingAdjacentInitialTerminalBase k + 1) := by
  let c := triplingAdjacentInitialTerminalBase k
  let f := triplingAdjacentInitialTerminalHelper k
  have hF := hbelow f (by dsimp [f, triplingAdjacentInitialTerminalHelper]; omega)
    (by dsimp [f, triplingAdjacentInitialTerminalHelper]; omega) hprice
  have hC2 : shortcutStep^[2] c = 116 + 243 * k :=
    adjacentTerminalWord 154 324 116 243 2 k (by decide) (by decide) (by decide)
  have hF5 : shortcutStep^[5] f = c + 1 := by
    rw [show c + 1 = 155 + 324 * k by dsimp [c, triplingAdjacentInitialTerminalBase]; omega]
    exact adjacentTerminalWord 550 1152 155 324 5 k (by decide) (by decide) (by decide)
  have hF7 : shortcutStep^[7] (9 * f - 1) = 116 + 243 * k := by
    rw [show 9 * f - 1 = 4949 + 10368 * k by dsimp [f, triplingAdjacentInitialTerminalHelper]; omega]
    exact adjacentTerminalWord 4949 10368 116 243 7 k (by decide) (by decide) (by decide)
  calc
    P c ↔ P (9 * f - 1) := (adjacentTerminalLabel hp hC2).trans (adjacentTerminalLabel hp hF7).symm
    _ ↔ P f := hF.symm
    _ ↔ P (c + 1) := adjacentTerminalLabel hp hF5

/-- The two possible phases of the odd cofactor give a free merger at one
of two prescribed pairs of consecutive negative phases. -/
theorem triplingAdjacentTerminal_eightOrFive {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {y : ℕ} (hy : 0 < y) :
    (P (2 ^ 8 * y - 1) ↔ P (2 ^ 8 * (3 * y) - 1)) ∨
      (P (3 ^ 5 * y - 1) ↔ P (3 ^ 6 * y - 1)) := by
  obtain ⟨r, u, hodd, hshape⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  let x := 3 ^ r * u
  have hx := Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul hodd : Odd x)
  have norm (h t : ℕ) (ht : 0 < t) :
      P (2 ^ h * t - 1) ↔ P (3 ^ h * t - 1) := adjacentTerminalLabel hp (adaptive_odd_shift h t ht)
  by_cases hphase : x % 4 = 3
  · left
    rw [hshape, ← mul_assoc, ← pow_add,
      show 2 ^ 8 * (3 * (2 ^ r * u)) = 2 ^ (8 + r) * (3 * u) by rw [pow_add]; ring]
    have hl := norm (8 + r) u hodd.pos
    have hr := norm (8 + r) (3 * u) (Nat.mul_pos (by decide) hodd.pos)
    rw [show (3 : ℕ) ^ (8 + r) * u = 3 ^ 8 * x by simp only [x, pow_add, mul_assoc]] at hl
    rw [show (3 : ℕ) ^ (8 + r) * (3 * u) = 3 * (3 ^ 8 * x) by dsimp [x]; rw [pow_add]; ring] at hr
    exact hl.trans ((adaptive_free_phase hp (show (3 ^ 8 * x) % 4 = 3 by norm_num; omega)).trans hr.symm)
  · right
    have hphase' : x % 4 = 1 := by omega
    rw [hshape, show 3 ^ 5 * (2 ^ r * u) = 2 ^ r * (3 ^ 5 * u) by ring,
      show 3 ^ 6 * (2 ^ r * u) = 2 ^ r * (3 ^ 6 * u) by ring]
    have hl := norm r (3 ^ 5 * u) (Nat.mul_pos (by decide) hodd.pos)
    have hr := norm r (3 ^ 6 * u) (Nat.mul_pos (by decide) hodd.pos)
    rw [show (3 : ℕ) ^ r * (3 ^ 5 * u) = 3 ^ 5 * x by dsimp [x]; ring] at hl
    rw [show (3 : ℕ) ^ r * (3 ^ 6 * u) = 3 * (3 ^ 5 * x) by dsimp [x]; ring] at hr
    exact hl.trans ((adaptive_free_phase hp (show (3 ^ 5 * x) % 4 = 3 by norm_num; omega)).trans hr.symm)

/-- A contracted adjacent pair either has its own free negative return or
uses three fixed affine attachments to the opposite free phase. -/
theorem triplingAdjacentContractedTerminal_of_prices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k : ℕ}
    (hc : triplingAdjacentContractedTerminalBase k % 9 = 1)
    (he : triplingAdjacentContractedTerminalSecond k % 9 = 1)
    (hf : triplingAdjacentContractedTerminalThird k % 9 = 1)
    (hpriceC : W (triplingAdjacentContractedTerminalBase k) < W b)
    (hpriceE : W (triplingAdjacentContractedTerminalSecond k) < W b)
    (hpriceF : W (triplingAdjacentContractedTerminalThird k) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingAdjacentContractedTerminalBase k) ↔ P (triplingAdjacentContractedTerminalBase k + 1) := by
  let c := triplingAdjacentContractedTerminalBase k
  let e := triplingAdjacentContractedTerminalSecond k
  let f := triplingAdjacentContractedTerminalThird k
  let y := 6 + 9 * k
  have hCL : shortcutStep^[1] c = 2 ^ 8 * y - 1 := by
    rw [show 2 ^ 8 * y - 1 = 1535 + 2304 * k by dsimp [y]; omega]
    exact adjacentTerminalWord 3070 4608 1535 2304 1 k (by decide) (by decide) (by decide)
  have hCR : shortcutStep^[1] (c + 1) = 2 ^ 8 * (3 * y) - 1 := by
    rw [show c + 1 = 3071 + 4608 * k by dsimp [c, triplingAdjacentContractedTerminalBase]; omega,
      show 2 ^ 8 * (3 * y) - 1 = 4607 + 6912 * k by dsimp [y]; omega]
    exact adjacentTerminalWord 3071 4608 4607 6912 1 k (by decide) (by decide) (by decide)
  rcases triplingAdjacentTerminal_eightOrFive hp (show 0 < y by dsimp [y]; omega) with hdirect | hbridge
  · exact (adjacentTerminalLabel hp hCL).trans (hdirect.trans (adjacentTerminalLabel hp hCR).symm)
  · have hC := hbelow c (by dsimp [c, triplingAdjacentContractedTerminalBase]; omega) hc hpriceC
    have hE := hbelow e (by dsimp [e, triplingAdjacentContractedTerminalSecond]; omega) he hpriceE
    have hF := hbelow f (by dsimp [f, triplingAdjacentContractedTerminalThird]; omega) hf hpriceF
    have hC5 : shortcutStep^[5] (9 * c - 1) = 7771 + 11664 * k := by
      rw [show 9 * c - 1 = 27629 + 41472 * k by dsimp [c, triplingAdjacentContractedTerminalBase]; omega]
      exact adjacentTerminalWord 27629 41472 7771 11664 5 k (by decide) (by decide) (by decide)
    have hE7 : shortcutStep^[7] e = 7771 + 11664 * k :=
      adjacentTerminalWord 36838 55296 7771 11664 7 k (by decide) (by decide) (by decide)
    have hE11 : shortcutStep^[11] (9 * e - 1) = 3 ^ 5 * y - 1 := by
      rw [show 9 * e - 1 = 331541 + 497664 * k by dsimp [e, triplingAdjacentContractedTerminalSecond]; omega,
        show 3 ^ 5 * y - 1 = 1457 + 2187 * k by dsimp [y]; omega]
      exact adjacentTerminalWord 331541 497664 1457 2187 11 k (by decide) (by decide) (by decide)
    have hF16 : shortcutStep^[16] (9 * f - 1) = 3 ^ 6 * y - 1 := by
      rw [show 9 * f - 1 = 393011 + 589824 * k by dsimp [f, triplingAdjacentContractedTerminalThird]; omega,
        show 3 ^ 6 * y - 1 = 4373 + 6561 * k by dsimp [y]; omega]
      exact adjacentTerminalWord 393011 589824 4373 6561 16 k (by decide) (by decide) (by decide)
    have hF8 : shortcutStep^[8] f = 2 ^ 8 * (3 * y) - 1 := by
      rw [show 2 ^ 8 * (3 * y) - 1 = 4607 + 6912 * k by dsimp [y]; omega]
      exact adjacentTerminalWord 43668 65536 4607 6912 8 k (by decide) (by decide) (by decide)
    calc
      P c ↔ P (9 * c - 1) := hC
      _ ↔ P e := (adjacentTerminalLabel hp hC5).trans (adjacentTerminalLabel hp hE7).symm
      _ ↔ P (9 * e - 1) := hE
      _ ↔ P (9 * f - 1) := (adjacentTerminalLabel hp hE11).trans (hbridge.trans (adjacentTerminalLabel hp hF16).symm)
      _ ↔ P f := hF.symm
      _ ↔ P (c + 1) := (adjacentTerminalLabel hp hF8).trans (adjacentTerminalLabel hp hCR).symm

private theorem adjacentTerminal_avoid {n m r g : ℕ} (h : g ∣ m) (hne : n % g ≠ r % g) :
    n % m ≠ r := by
  intro he
  exact hne ((Nat.mod_mod_of_dvd n h).symm.trans (congrArg (· % g) he))

private theorem adjacentTerminal_evenUnit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {n : ℕ} (h2 : n % 2 = 0) (h0 : n % 32 ≠ 0) (h8 : n % 32 ≠ 24)
    (h1 : n % 4782969 ≠ 1) (h17 : n % 4782969 ≠ 4782952) : W n ≤ n := by
  have hAvoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : n % m ≠ r :=
    adjacentTerminal_avoid hm (by omega)
  have hs0 : n % 1099511627776 ≠ 0 := adjacentTerminal_avoid (by decide : 32 ∣ 1099511627776) h0
  have hs8 : n % 1099511627776 ≠ 1099511627768 :=
    adjacentTerminal_avoid (by decide : 32 ∣ 1099511627776) h8
  have hb17 : n % 1099511627776 ≠ 1099511627759 := hAvoid (by decide) (by decide)
  have hb1 : n % 1099511627776 ≠ 1099511627775 := hAvoid (by decide) (by decide)
  have hb16 : n % 16 ≠ 1 := hAvoid (by decide) (by decide)
  have hb13 : n % 8192 ≠ 2031 := hAvoid (by decide) (by decide)
  have hb18 : n % 262144 ≠ 194543 := hAvoid (by decide) (by decide)
  have hext : extendedTriplingWeight n = n := by
    simp only [extendedTriplingWeight, hs0, hs8, hb17, hb1, hb16, hb13, h1, h17, ite_false, one_mul]
  exact hW.2.2 n hext (Or.inl (by omega)) hb18

private theorem adjacentTerminal_evenUnit81 {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {n : ℕ} (h2 : n % 2 = 0) (h0 : n % 32 ≠ 0) (h8 : n % 32 ≠ 24)
    (h1 : n % 81 ≠ 1) (h17 : n % 81 ≠ 64) : W n ≤ n :=
  adjacentTerminal_evenUnit hW h2 h0 h8
    (adjacentTerminal_avoid (by decide : 81 ∣ 4782969) h1)
    (adjacentTerminal_avoid (by decide : 81 ∣ 4782969) h17)

/-- The parent ternary class protects the single helper at unit price. -/
theorem triplingAdjacentInitialTerminal_of_compatible {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hraw : 4 * c < b) (h2 : c % 4 = 2) (hc : c % 6561 = 3799)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P c ↔ P (c + 1) := by
  let k := c / 324
  let f := triplingAdjacentInitialTerminalHelper k
  have hshape : c = triplingAdjacentInitialTerminalBase k := by
    have hc81 : c % 81 = 73 := by omega
    have hm : c % 324 = 154 := by omega
    simpa only [triplingAdjacentInitialTerminalBase, k, hm] using (Nat.mod_add_div c 324).symm
  have hf32 : f % 32 = 6 := by dsimp [f, triplingAdjacentInitialTerminalHelper]; omega
  have hrel : 9 * f = 32 * c + 22 := by
    rw [hshape]
    dsimp [f, triplingAdjacentInitialTerminalHelper, triplingAdjacentInitialTerminalBase]
    ring
  have hf729 : f % 729 = 388 := by omega
  have hw := adjacentTerminal_evenUnit hW (n := f) (by omega) (by omega) (by omega)
    (adjacentTerminal_avoid (by decide : 729 ∣ 4782969) (by omega))
    (adjacentTerminal_avoid (by decide : 729 ∣ 4782969) (by omega))
  have h4 : f < 4 * c := by omega
  have hprice : W f < W b := hw.trans_lt ((h4.trans hraw).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  rw [hshape]
  exact triplingAdjacentInitialTerminal_of_price hp hprice hbelow

/-- The ternary residue of a contracted base protects every helper in the
three-comparison signed return. -/
theorem triplingAdjacentContractedTerminal_of_compatible {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hraw : 21 * c < b) (hbin : c % 1536 = 1534) (hc : c % 729 = 37)
    (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (c + 1) := by
  let k := c / 4608
  let e := triplingAdjacentContractedTerminalSecond k
  let f := triplingAdjacentContractedTerminalThird k
  have hshape : c = triplingAdjacentContractedTerminalBase k := by
    have hc9 : c % 9 = 1 := by omega
    have hm : c % 4608 = 3070 := by omega
    simpa only [triplingAdjacentContractedTerminalBase, k, hm] using (Nat.mod_add_div c 4608).symm
  have hc32 : c % 32 = 30 := by omega
  have he32 : e % 32 = 6 := by dsimp [e, triplingAdjacentContractedTerminalSecond]; omega
  have hf32 : f % 32 = 20 := by dsimp [f, triplingAdjacentContractedTerminalThird]; omega
  have hE : e = 12 * c - 2 := by
    rw [hshape]
    dsimp [e, triplingAdjacentContractedTerminalSecond, triplingAdjacentContractedTerminalBase]
    omega
  have hF : 9 * f = 128 * c + 52 := by
    rw [hshape]
    dsimp [f, triplingAdjacentContractedTerminalThird, triplingAdjacentContractedTerminalBase]
    ring
  have hc81 : c % 81 = 37 := by omega
  have he81 : e % 81 = 37 := by omega
  have hf81 : f % 81 = 46 := by omega
  have hwC := adjacentTerminal_evenUnit81 hW (n := c) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hwE := adjacentTerminal_evenUnit81 hW (n := e) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hwF := adjacentTerminal_evenUnit81 hW (n := f) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hbound : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hpriceC : W c < W b := hwC.trans_lt ((show c < b by omega).trans_le hbound)
  have hpriceE : W e < W b := hwE.trans_lt ((show e < b by omega).trans_le hbound)
  have hpriceF : W f < W b := hwF.trans_lt ((show f < b by omega).trans_le hbound)
  rw [hshape] at hpriceC ⊢
  have hc9 : triplingAdjacentContractedTerminalBase k % 9 = 1 := hshape ▸ (by omega : c % 9 = 1)
  exact triplingAdjacentContractedTerminal_of_prices hp hc9 (by omega : e % 9 = 1)
    (by omega : f % 9 = 1) hpriceC hpriceE hpriceF hbelow

/-- For an adjacent pair below a multiple of four, one admissible doubling
of its quarter suffices whenever the two upper odd phases merge freely. -/
theorem triplingAdjacentOddQuarter_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b h u : ℕ} (hu : 0 < u)
    (hphase : (3 ^ h * u) % 4 = 3) (h9 : (2 * (2 ^ h * u)) % 9 = 1)
    (hprice : W (2 * (2 ^ h * u)) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (4 * (2 ^ h * u) - 1) ↔ P (4 * (2 ^ h * u)) := by
  let n := 2 ^ h * u
  have hn : 0 < n := by dsimp [n]; positivity
  let k := n - 1
  have hl : shortcutStep^[2] (4 * n - 1) = 9 * n - 1 := by
    rw [show 4 * n - 1 = 3 + 4 * k by dsimp [k]; omega]
    have he := adjacentTerminalWord 3 4 8 9 2 k (by decide) (by decide) (by decide)
    rw [he]
    dsimp [k]
    omega
  have hhalves : P (4 * n) ↔ P n := adjacentTerminalLabel hp (shortcutFork_halvings 2 n)
  have hhalf : P (2 * n) ↔ P n := adjacentTerminalLabel hp (shortcutFork_halvings 1 n)
  have hL := adjacentTerminalLabel hp (adaptive_odd_shift h (9 * u) (by positivity))
  have hR := adjacentTerminalLabel hp (adaptive_odd_shift (h + 1) (9 * u) (by positivity))
  rw [show (2 : ℕ) ^ h * (9 * u) = 9 * n by dsimp [n]; ring,
    show (3 : ℕ) ^ h * (9 * u) = 9 * (3 ^ h * u) by ring] at hL
  rw [pow_succ (2 : ℕ), pow_succ (3 : ℕ),
    show (2 : ℕ) ^ h * 2 * (9 * u) = 9 * (2 * n) by dsimp [n]; ring,
    show (3 : ℕ) ^ h * 3 * (9 * u) = 3 * (9 * (3 ^ h * u)) by ring] at hR
  have hm := adaptive_free_phase hp (show (9 * (3 ^ h * u)) % 4 = 3 by omega)
  have hcompare := hbelow (2 * n) (by omega) h9 hprice
  exact (adjacentTerminalLabel hp hl).trans (hL.trans (hm.trans (hR.symm.trans
    (hcompare.symm.trans (hhalf.trans hhalves.symm)))))

/-- These terminal guards can be used after any number of earlier affordable
adjacent contractions. -/
def TriplingAdjacentTerminalCovered (c : ℕ) : Prop :=
  c % 16 = 11 ∨ (c % 4 = 2 ∧ c % 6561 = 3799) ∨ (c % 1536 = 1534 ∧ c % 729 = 37)

theorem triplingAdjacentTerminal_of_guard {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (htri : c % 81 = 37 ∨ c % 81 = 73) (hraw : 21 * c < b)
    (hguard : TriplingAdjacentTerminalCovered c) (hbelow : TriplingAgreementBelowWith W P b) :
    P c ↔ P (c + 1) := by
  rcases hguard with h16 | ⟨h2, hc⟩ | ⟨hbin, hc⟩
  · let n := c / 4 + 1
    have hn : 0 < n := by dsimp [n]; omega
    have hc : c = 4 * n - 1 := by dsimp [n]; omega
    have h4 : n % 4 = 3 := by dsimp [n]; omega
    have h8 : (2 * n) % 8 = 6 := by omega
    have hm : (2 * n) % 81 = 19 ∨ (2 * n) % 81 = 37 := by
      rcases htri with h | h <;> omega
    have hw := adjacentTerminal_evenUnit81 hW (n := 2 * n)
      (by omega) (by omega) (by omega) (by rcases hm with hh | hh <;> omega)
      (by rcases hm with hh | hh <;> omega)
    have hcost : W (2 * n) < W b :=
      hw.trans_lt ((show 2 * n < b by omega).trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
    have h9 : (2 * n) % 9 = 1 := by rcases hm with hh | hh <;> omega
    have h := triplingAdjacentOddQuarter_of_price hp (h := 0) hn
      (by simpa only [pow_zero, one_mul] using h4)
      (by simpa only [pow_zero, one_mul] using h9)
      (by simpa only [pow_zero, one_mul] using hcost) hbelow
    simp only [pow_zero, one_mul] at h
    rw [← hc, show 4 * n = c + 1 by omega] at h
    exact h
  · exact triplingAdjacentInitialTerminal_of_compatible hp hW (by omega) h2 hc hbelow
  · exact triplingAdjacentContractedTerminal_of_compatible hp hW hraw hbin hc hbelow

theorem triplingAdjacentTerminal_iteratedBounds (j : ℕ) {c : ℕ} (hc : 2 ≤ c)
    (htri : c % 81 = 37 ∨ c % 81 = 73) (hprec : 32768 ^ j ∣ triplingAdjacentDisplacement c) :
    2 ≤ triplingAdjacentContractedBase^[j] c ∧ triplingAdjacentContractedBase^[j] c ≤ c ∧
      ((triplingAdjacentContractedBase^[j] c) % 81 = 37 ∨ (triplingAdjacentContractedBase^[j] c) % 81 = 73) := by
  induction j generalizing c with
  | zero => exact ⟨hc, le_rfl, htri⟩
  | succ j ih =>
      obtain ⟨u, hu⟩ := hprec
      have hD : triplingAdjacentDisplacement c = 32768 * (32768 ^ j * u) := by rw [hu, pow_succ]; ring
      have hg := triplingAdjacentDescent_guardOfDisplacement hc ⟨_, hD⟩
      let k := c / 32768
      have hshape : c = 27974 + 32768 * k := by simpa only [k, hg] using (Nat.mod_add_div c 32768).symm
      have hnext : triplingAdjacentContractedBase c = 16804 + 19683 * k := by
        rw [hshape, triplingAdjacentContractedBase]
        omega
      have hnewmin : 2 ≤ triplingAdjacentContractedBase c := by omega
      have hnewle : triplingAdjacentContractedBase c ≤ c := by omega
      have hnewtri : triplingAdjacentContractedBase c % 81 = 37 := by omega
      have hmetric := triplingAdjacentDescent_displacement hg
      rw [hD, show 19683 * (32768 * (32768 ^ j * u)) = 32768 * (32768 ^ j * (19683 * u)) by ring] at hmetric
      have hnewprec : 32768 ^ j ∣ triplingAdjacentDisplacement (triplingAdjacentContractedBase c) :=
        ⟨19683 * u, Nat.eq_of_mul_eq_mul_left (by decide) hmetric⟩
      rw [iterate_succ_apply]
      obtain ⟨ha, hb, hd⟩ := ih hnewmin (Or.inl hnewtri) hnewprec
      exact ⟨ha, hb.trans hnewle, hd⟩

def TriplingLowerPhaseThirtyFour149DepthOneTerminalCovered (b : ℕ) : Prop :=
  ∃ d D δ u t k j : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * (461 + 512 * k) ∧
    32768 ^ j ∣ triplingAdjacentDisplacement (73 + 81 * k) ∧
    TriplingAdjacentTerminalCovered (triplingAdjacentContractedBase^[j] (73 + 81 * k))

/-- The initial adjacent base has a fixed ternary residue across the whole parent. -/
theorem triplingAdjacentTerminal_parentResidue {δ t k : ℕ} (hδ : δ ≤ 1)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * (461 + 512 * k)) :
    (73 + 81 * k) % 6561 = 3799 := by
  have hRmod : (triplingLowerPhaseThirtyFour149Neighbor δ t) % 6561 = 317 := by
    have hd : 6561 ∣ 3 ^ (113 - δ) := by
      rw [show (6561 : ℕ) = 3 ^ 8 by decide]
      exact pow_dvd_pow 3 (by omega)
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd.trans (dvd_mul_right _ _))]
  have hLinear : 1024 * (73 + 81 * k) = 81 * triplingLowerPhaseThirtyFour149Neighbor δ t + 70 := by
    rw [hR]
    ring
  have hcMod : Nat.ModEq 6561 (1024 * (73 + 81 * k)) (1024 * 3799) := by
    change (1024 * (73 + 81 * k)) % 6561 = (1024 * 3799) % 6561
    rw [hLinear, Nat.add_mod, Nat.mul_mod, hRmod]
  exact hcMod.cancel_left_of_coprime (by decide : Nat.Coprime 6561 1024)

/-- Every legal contraction fixes the same ternary residue at its endpoint. -/
theorem triplingAdjacentContractedBase_mod729 {c : ℕ} (hc : c % 32768 = 27974) :
    triplingAdjacentContractedBase c % 729 = 37 := by
  let k := c / 32768
  have hshape : c = 27974 + 32768 * k := by simpa only [k, hc] using (Nat.mod_add_div c 32768).symm
  rw [show triplingAdjacentContractedBase c = 16804 + 19683 * k by
    rw [hshape, triplingAdjacentContractedBase]; omega]
  omega

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneTerminalCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowerPhaseThirtyFour149DepthOneTerminalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, k, j, hδ, hM, hd, rfl, hu, ht, hR, hdepth, hend⟩ := h
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  have hcoef : 27 * (1151416451 + 3 ^ (113 - δ)) ≤ 16 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
  have hwide : 27 * triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 16 * (2 ^ d * u) := calc
    _ ≤ (27 * (1151416451 + 3 ^ (113 - δ))) * t := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsize
    _ ≤ (16 * 2 ^ (180 - δ)) * t := Nat.mul_le_mul_right _ hcoef
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  rw [hR] at hwide ⊢
  let c := 73 + 81 * k
  have h21 : 21 * c < 2 ^ d * u := by dsimp [c]; omega
  have htri : c % 81 = 37 ∨ c % 81 = 73 := Or.inr (by dsimp [c]; omega)
  have hmin : 2 ≤ c := by dsimp [c]; omega
  have hInv := triplingAdjacentTerminal_iteratedBounds j hmin htri hdepth
  apply (triplingDepthOneParent_iff_adjacentDescent hp k).mpr
  apply (triplingAdjacentDescent_iff_iterated hp hW hbelow j hmin htri (by omega) hdepth).mpr
  exact triplingAdjacentTerminal_of_guard hp hW hInv.2.2 (by omega : 21 * (triplingAdjacentContractedBase^[j] c) <
    2 ^ d * u) hend hbelow

#print axioms triplingAdjacentInitialTerminal_of_price
#print axioms triplingAdjacentContractedTerminal_of_prices
#print axioms triplingAdjacentOddQuarter_of_price
#print axioms triplingAdjacentTerminal_iteratedBounds
#print axioms triplingAdjacentTerminal_parentResidue
#print axioms triplingAdjacentContractedBase_mod729
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneTerminalCovered

end CollatzConjecture
