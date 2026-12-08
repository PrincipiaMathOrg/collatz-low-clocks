import Collatz.Ledger.TriplingResonantDepthZero

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

/-- At index `2 * i`, the small comparison joins the pure label to the
shifted label. At index `2 * i + 1`, it joins to the next pure label. -/
def triplingPositiveSmallPhaseBase (t k : ℕ) : ℕ :=
  1 + (if k % 2 = 0 then 12 else 24) * (3 ^ (k / 2 - 1) * t)

private theorem smallPhaseBase_le_succ (t k : ℕ) (hk : 2 ≤ k) :
    triplingPositiveSmallPhaseBase t k ≤ triplingPositiveSmallPhaseBase t (k + 1) := by
  by_cases he : k % 2 = 0
  · have hn : (k + 1) % 2 ≠ 0 := by omega
    simp only [triplingPositiveSmallPhaseBase, ite_eq_left he, ite_eq_right hn,
      show (k + 1) / 2 = k / 2 by omega]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 12 ≤ 24)) 1
  · have hn : (k + 1) % 2 = 0 := by omega
    simp only [triplingPositiveSmallPhaseBase, ite_eq_right he, ite_eq_left hn,
      show (k + 1) / 2 - 1 = (k / 2 - 1) + 1 by omega, pow_succ]
    rw [show 12 * (3 ^ (k / 2 - 1) * 3 * t) = 36 * (3 ^ (k / 2 - 1) * t) by ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 24 ≤ 36)) 1

private theorem smallPhaseBase_mono (t : ℕ) {a z : ℕ} (ha : 4 ≤ a) (haz : a ≤ z) :
    triplingPositiveSmallPhaseBase t a ≤ triplingPositiveSmallPhaseBase t z := by
  have hmono : Monotone (fun k : ℕ => triplingPositiveSmallPhaseBase t (k + 4)) := by
    apply monotone_nat_of_le_succ
    intro k
    change triplingPositiveSmallPhaseBase t (k + 4) ≤ triplingPositiveSmallPhaseBase t (k + 1 + 4)
    rw [show k + 1 + 4 = k + 4 + 1 by omega]
    exact smallPhaseBase_le_succ t (k + 4) (by omega)
  have hm := hmono (show a - 4 ≤ z - 4 by omega)
  simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel (ha.trans haz)] using hm

private theorem smallPhaseStep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b t k : ℕ} (ht : Odd t) (hk : 4 ≤ k)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase t k < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel t (k / 2) (k % 2)) ↔
      P (triplingMixedPhaseLabel t ((k + 1) / 2) ((k + 1) % 2)) := by
  let i := k / 2
  let q := 3 ^ (i - 1) * t
  have hi : 2 ≤ i := by dsimp [i]; omega
  have hq : Odd q := ((by decide : Odd 3).pow).mul ht
  have hq3 : 3 ∣ q := (Nat.pow_dvd_pow 3 (by omega : 1 ≤ i - 1)).trans (dvd_mul_right _ _)
  have hs (s : ℕ) : 3 ^ (s + 1) * q = 3 ^ (i + s) * t := by
    dsimp only [q]
    rw [← mul_assoc, ← pow_add, show s + 1 + (i - 1) = i + s by omega]
  have hl : 3 * q = 3 ^ i * t := by
    simpa only [Nat.zero_add, Nat.add_zero, pow_one] using hs 0
  have hm : 27 * q + 2 = 2 + 3 ^ (i + 2) * t := by
    rw [show 27 * q = 3 ^ (i + 2) * t from hs 2, Nat.add_comm]
  have hr : 9 * q = 3 ^ (i + 1) * t := hs 1
  by_cases he : k % 2 = 0
  · have hprice' : W (1 + 12 * q) < W b := (hcap _).trans_lt (by
      simpa only [triplingPositiveSmallPhaseBase, ite_eq_left he, i, q] using hprice)
    have hh := triplingPositive_firstSmallEdge hp hq hq3 hprice' hbelow
    rw [he, show (k + 1) % 2 = 1 by omega, show (k + 1) / 2 = i by dsimp [i]; omega]
    change P (3 ^ i * t) ↔ P (2 + 3 ^ (i + 2) * t)
    simpa only [hl, hm] using hh
  · have hprice' : W (1 + 24 * q) < W b := (hcap _).trans_lt (by
      simpa only [triplingPositiveSmallPhaseBase, ite_eq_right he, i, q] using hprice)
    have hh := triplingPositive_secondSmallEdge hp hq hq3 hprice' hbelow
    rw [show k % 2 = 1 by omega, show (k + 1) % 2 = 0 by omega,
      show (k + 1) / 2 = i + 1 by dsimp [i]; omega]
    change P (2 + 3 ^ (i + 2) * t) ↔ P (3 ^ (i + 1) * t)
    simpa only [hm, hr] using hh

/-- The last forward edge is the most expensive comparison in the full-cap
window of consecutive pure and shifted positive phase labels. -/
theorem triplingPositive_smallPhaseCapWindow {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b t a z : ℕ} (ht : Odd t) (ha : 4 ≤ a) (haz : a < z)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase t (z - 1) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingMixedPhaseLabel t (a / 2) (a % 2)) ↔ P (triplingMixedPhaseLabel t (z / 2) (z % 2)) := by
  let Q (k : ℕ) := P (triplingMixedPhaseLabel t (k / 2) (k % 2))
  have hpath (m : ℕ) (hm : a + m ≤ z) : Q a ↔ Q (a + m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : 1048576 * triplingPositiveSmallPhaseBase t (a + m) < W b :=
        (Nat.mul_le_mul_left _ (smallPhaseBase_mono t (ha.trans (Nat.le_add_right _ _)) (by omega))).trans_lt hprice
      rw [Nat.add_succ]
      exact (ih (by omega)).trans (smallPhaseStep hp hcap ht (by omega) hstep hbelow)
  simpa only [Nat.add_sub_of_le haz.le, Q] using hpath (z - a) (by omega)

/-- Two lifts of 1 with the same ternary scale are joined at any positive
clock offset for which the last small comparison fits the cap. -/
theorem triplingPositive_clockOffsetWithCap {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b t n E offset : ℕ} (ht : Odd t) (hn : 3 ≤ n / 2 + E) (hoff : 0 < offset)
    (hprice : 1048576 * triplingPositiveSmallPhaseBase t (n + offset + 2 * E - 3) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 ^ n * (3 ^ E * t)) ↔ P (1 + 2 ^ (n + offset) * (3 ^ E * t)) := by
  let i := n / 2 + E - 1
  let j := (n + offset) / 2 + E - 1
  let a := 2 * i + n % 2
  let z := 2 * j + (n + offset) % 2
  have ha : a = n + 2 * E - 2 := by dsimp [a, i]; omega
  have hz : z = n + offset + 2 * E - 2 := by dsimp [z, j]; omega
  have hcost : 1048576 * triplingPositiveSmallPhaseBase t (z - 1) < W b := by
    rw [hz, show n + offset + 2 * E - 2 - 1 = n + offset + 2 * E - 3 by omega]
    exact hprice
  have hwindow := triplingPositive_smallPhaseCapWindow hp hcap ht (by omega : 4 ≤ a)
    (by omega : a < z) hcost hbelow
  rw [show a / 2 = i by dsimp [a]; omega, show a % 2 = n % 2 by dsimp [a]; omega,
    show z / 2 = j by dsimp [z]; omega, show z % 2 = (n + offset) % 2 by dsimp [z]; omega] at hwindow
  have hl := triplingRationalBridgePhase hp (n := n) (E := E) (i := i) ht (by dsimp [i]; omega)
  have hr := triplingRationalBridgePhase hp (n := n + offset) (E := E) (i := j) ht (by dsimp [j]; omega)
  exact hl.trans (hwindow.trans hr.symm)

private theorem clockOffsetLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- References 5 and `2 ^ r` give a clock offset of `4 - r` and the same
ternary scale. The longest of the three offsets fits at twice `w`. -/
theorem triplingLateClockMixedOffset_afterStep {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w r : ℕ} (hw : 0 < w) (h64 : 64 ∣ w) (hr : 1 ≤ r) (hr' : r ≤ 3)
    (hprice : 2097152 * w ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * w + 5) ↔ P (9 * w + 2 ^ r) := by
  obtain ⟨w₀, hw₀⟩ := h64
  obtain ⟨e, t, hpart, ht⟩ := adaptive_exists_odd_part w₀ (by omega)
  let k := e / 2
  let x := 4 ^ k * t
  let q := 3 ^ (k + 1) * t
  have hx : 0 < x := by have := ht.pos; dsimp [x]; positivity
  have hqsize : q ≤ 3 * x := by
    have hpow : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
    rw [show q = 3 * (3 ^ k * t) by dsimp [q]; rw [pow_succ]; ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t hpow)
  have hsize (m : ℕ) (hm : m + 2 * k ≤ e) : 64 * (2 ^ m * x) ≤ w := by
    have hpow : 2 ^ m * 4 ^ k ≤ (2 : ℕ) ^ e := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) hm
    rw [hw₀, hpart]
    apply Nat.mul_le_mul_left
    dsimp [x]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hpow
  let offset := 4 - r
  let last := e + 2 + offset + 2 * 2 - 3
  have hlast : last ≤ e + 6 := by dsimp [last, offset]; omega
  have hfirst : 4 ≤ last := by dsimp [last, offset]; omega
  have htop : triplingPositiveSmallPhaseBase t (e + 6) < 2 * w := by
    have hscale : 3 ^ ((e + 6) / 2 - 1) * t = 3 * q := by
      rw [show (e + 6) / 2 - 1 = k + 2 by dsimp [k]; omega]
      dsimp [q]
      simp only [pow_add]
      ring
    rw [triplingPositiveSmallPhaseBase, hscale]
    by_cases he : e % 2 = 0
    · rw [ite_eq_left (by omega : (e + 6) % 2 = 0)]
      have hs := hsize 0 (by dsimp [k]; omega)
      omega
    · rw [ite_eq_right (by omega : (e + 6) % 2 ≠ 0)]
      have hs := hsize 1 (by dsimp [k]; omega)
      omega
  have hcost : 1048576 * triplingPositiveSmallPhaseBase t last < W b := by
    have hs := (smallPhaseBase_mono t hfirst hlast).trans_lt htop
    have hs' := Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < (1048576 : ℕ))
    rw [← mul_assoc, show (1048576 : ℕ) * 2 = 2097152 by decide] at hs'
    exact hs'.trans_le hprice
  have hl : shortcutStep^[4] (3 * w + 5) = 1 + 2 ^ (e + 2) * (3 ^ 2 * t) := by
    rw [show 3 * w + 5 = 5 + 2 ^ 4 * (2 ^ (e + 2) * (3 * t)) by
      rw [hw₀, hpart, pow_add]; ring, shortcutIterate_add_pow]
    change 1 + 3 * (2 ^ (e + 2) * (3 * t)) = _
    ring
  have hz : shortcutStep^[r] (9 * w + 2 ^ r) = 1 + 2 ^ (e + 2 + offset) * (3 ^ 2 * t) := by
    have hpow : 2 ^ r * 2 ^ (e + 2 + offset) = (2 : ℕ) ^ (e + 6) := by
      rw [← pow_add, show r + (e + 2 + offset) = e + 6 by dsimp [offset]; omega]
    rw [show 9 * w + 2 ^ r = 2 ^ r * (1 + 2 ^ (e + 2 + offset) * (3 ^ 2 * t)) by
      rw [mul_add, ← mul_assoc, hpow, hw₀, hpart, pow_add]; ring, shortcutFork_halvings]
  have hc := triplingPositive_clockOffsetWithCap hp hcap (n := e + 2) (E := 2) (offset := offset) ht
    (by omega : 3 ≤ (e + 2) / 2 + 2) (by dsimp [offset]; omega : 0 < offset) hcost hbelow
  exact (clockOffsetLabel hp hl).trans (hc.trans (clockOffsetLabel hp hz).symm)

/-- The cofactor comparison at clock 85 for all positive multiples of 64. -/
theorem triplingLateClockMixedOffset_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (h64 : 64 ∣ w) (hprice : 2097152 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 3) ↔ P (6 * w + 1) := by
  have hl : shortcutStep (2 * w + 3) = 3 * w + 5 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  have hr : shortcutStep (6 * w + 1) = 9 * w + 2 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  have hc := triplingLateClockMixedOffset_afterStep hp hcap hw h64 (r := 1)
    (by decide) (by decide) hprice hbelow
  exact (clockOffsetLabel hp (l := 1) hl).trans (hc.trans (clockOffsetLabel hp (l := 1) hr).symm)

#print axioms triplingPositive_smallPhaseCapWindow
#print axioms triplingPositive_clockOffsetWithCap
#print axioms triplingLateClockMixedOffset_cofactor

end CollatzConjecture
