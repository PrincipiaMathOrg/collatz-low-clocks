import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.UpperTowerBypass50
import Collatz.Community.Ledger.LowerCash150

/-!
# The tower gate is exactly a Mersenne-type agreement, and every merge certificate pays it

Fix `h ≥ 230`, odd `w` and `k` with `2^h w = 17 + 243 k`, and put `B = 10 + 144 k`
(so `27 B + 2 = 2^(h+4) w`). Let `P` be shortcut-invariant and assume strict Below at `B`:
every `0 < y < B` has `P y ↔ P 1`.

* `gate_iff`: the gate `P B ↔ P (9B - 1)` (`TriplingOneFamilySparseRequests.Q P B`) holds
  **iff** `P (2^(h+2) w - 1) ↔ P 1`. No residue condition on `w` is used.
  The lower arm always pays (`LowerCash150.lower_cash`), and the upper arm reaches
  `2^(h+2) w - 1` in two steps (`UpperTowerBypass50.entry`). So on the whole tower the gate is
  the agreement of one Mersenne-type number `y = 2^(h+2) w - 1 ≈ 27B/4` with `1`.

* `gate_of_cert`: a *merge certificate* `(j, c, n, p)` is a finite check that
  `T^p (3^j c - 1) = T^p (c - 1)`, with `p ≤ n` and the odd counts differing by exactly `j`.
  By the affine shift it gives `T^p (3^j U - 1) = T^p (U - 1)` for **every** `U ≡ c (mod 2^n)`
  (`merge`). If `3 ≤ j ≤ h + 1` and `3^(h+2-j) w ≡ c (mod 2^n)`, the upper arm merges with
  `x = 2^(h+2-j) w - 1`, and `0 < x < B` because `27 < 2^(j+2)`. So the gate holds.
  The theorem is uniform in `h`. The landed `OneFamilyBypassGate.gate` is the single instance
  `j = 22`, `n = p = 50`, `c = 1095732433970217`.

Exact census (C, all odd classes mod `2^22`, `3 ≤ j ≤ 40`, `p ≤ 22`): certificates cover
7.0 % of odd residues `U` mod `2^22`, mostly with `j = 3`. Since `3` is a unit mod `2^n`, for
every `h` the same share of odd `w` is covered.
-/

namespace CollatzConjecture.TowerMersenneGate

open CollatzConjecture Function

theorem iterate_inv {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (s n : ℕ), P n ↔ P (shortcutStep^[s] n)
  | 0, _ => Iff.rfl
  | s + 1, n => by
    rw [Function.iterate_succ_apply]
    exact (hp n).trans (iterate_inv hp s _)

/-- The lower arm of the tower always pays under Below. -/
theorem lower_arm {h w k : ℕ} (hh : 230 ≤ h) (hv : 2 ^ h * w = 17 + 243 * k)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) :
    P (10 + 144 * k) ↔ P 1 := by
  have hdvd : 2 ^ 230 ∣ 17 + 243 * k := by
    rw [← hv]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 hh) w
  have hcash := LowerCash150.lower_cash hdvd
  clear hdvd hv hh
  have hpos := shortcutIterate_pos (n := 10 + 144 * k) (by positivity) 150
  refine (iterate_inv hp 150 _).trans (below _ hpos ?_)
  generalize shortcutStep^[150] (10 + 144 * k) = X at hcash hpos ⊢
  omega

/-- The upper arm of the tower is the Mersenne-type number `2^(h+2) w - 1`. -/
theorem upper_arm {h w k : ℕ} (hv : 2 ^ h * w = 17 + 243 * k)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    P (9 * (10 + 144 * k) - 1) ↔ P (2 ^ (h + 2) * w - 1) := by
  have e : 2 ^ (h + 2) * w = 4 * (2 ^ h * w) := by rw [pow_add]; ring
  rw [iterate_inv hp 2, UpperTowerBypass50.entry, e, hv]
  exact Iff.of_eq (congrArg P (by omega))

/-- **The tower gate is exactly a Mersenne-type agreement.** -/
theorem gate_iff {h w k : ℕ} (hh : 230 ≤ h) (hv : 2 ^ h * w = 17 + 243 * k)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) :
    (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) ↔ (P (2 ^ (h + 2) * w - 1) ↔ P 1) := by
  have hl := lower_arm hh hv hp below
  have hu := upper_arm (P := P) hv hp
  constructor
  · intro g; exact hu.symm.trans (g.symm.trans hl)
  · intro g; exact hl.trans (g.symm.trans hu.symm)

/-- A merge certificate: `T^p (3^j c - 1) = T^p (c - 1)` with odd counts differing by `j`. -/
def certOk (j c n p : ℕ) : Bool :=
  decide (0 < c) && decide (c < 2 ^ n) && decide (p ≤ n) &&
    (shortcutStep^[p] (3 ^ j * c - 1) == shortcutStep^[p] (c - 1)) &&
    (shortcutOddCount p (c - 1) == shortcutOddCount p (3 ^ j * c - 1) + j)

/-- A certificate merges `3^j U - 1` with `U - 1` on the whole class `U ≡ c (mod 2^n)`. -/
theorem merge {j c n p U : ℕ} (hc : certOk j c n p = true) (hU : U % 2 ^ n = c) :
    shortcutStep^[p] (3 ^ j * U - 1) = shortcutStep^[p] (U - 1) := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hc0, -⟩, hpn⟩, hT⟩, hodd⟩ := hc
  obtain ⟨t, rfl⟩ : ∃ t, U = c + 2 ^ n * t :=
    ⟨U / 2 ^ n, by rw [← hU]; exact (Nat.mod_add_div U _).symm⟩
  obtain ⟨d, rfl⟩ : ∃ d, n = p + d := ⟨n - p, by omega⟩
  have h3 : 1 ≤ 3 ^ j * c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have eA : 3 ^ j * (c + 2 ^ (p + d) * t) - 1 = (3 ^ j * c - 1) + 2 ^ p * (3 ^ j * 2 ^ d * t) := by
    have : 3 ^ j * (c + 2 ^ (p + d) * t) = 3 ^ j * c + 2 ^ p * (3 ^ j * 2 ^ d * t) := by
      rw [pow_add]; ring
    rw [this]; omega
  have eB : c + 2 ^ (p + d) * t - 1 = (c - 1) + 2 ^ p * (2 ^ d * t) := by
    have : c + 2 ^ (p + d) * t = c + 2 ^ p * (2 ^ d * t) := by rw [pow_add]; ring
    rw [this]; omega
  rw [eA, eB, shortcutIterate_add_two_pow_mul, shortcutIterate_add_two_pow_mul, hT, hodd, pow_add]
  ring

/-- **Every merge certificate pays the tower gate**, uniformly in `h`. -/
theorem gate_of_cert {h w k j c n p : ℕ} (hh : 230 ≤ h) (hj : 3 ≤ j) (hjh : j ≤ h + 1)
    (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hc : certOk j c n p = true) (hU : (3 ^ (h + 2 - j) * w) % 2 ^ n = c)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  refine (gate_iff hh hv hp below).mpr ?_
  obtain ⟨e, he2⟩ : ∃ e, h + 2 = j + e := ⟨h + 2 - j, by omega⟩
  have he : h + 2 - j = e := by omega
  rw [he] at hU
  rw [he2]
  -- the Mersenne number and its partner `x = 2^e w - 1`
  have hy : shortcutStep^[j + e] (2 ^ (j + e) * w - 1) = 3 ^ j * (3 ^ e * w) - 1 := by
    rw [shortcutIterate_two_pow_mul_sub_one, pow_add, mul_assoc]
  have hx : shortcutStep^[e] (2 ^ e * w - 1) = 3 ^ e * w - 1 :=
    shortcutIterate_two_pow_mul_sub_one e w
  have hm := merge hc hU
  have chain : P (2 ^ (j + e) * w - 1) ↔ P (2 ^ e * w - 1) := by
    rw [iterate_inv hp (j + e), hy, iterate_inv hp p, hm, ← iterate_inv hp p, ← hx,
      ← iterate_inv hp e]
  -- `0 < x < B`
  have he1 : 1 ≤ e := by omega
  have h2e : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
  have hA : 2 ≤ 2 ^ e * w := le_trans h2e (Nat.le_mul_of_pos_right _ hw)
  have h32 : 32 ≤ 2 ^ (j + 2) := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : 16 * (17 + 243 * k) = 2 ^ (j + 2) * (2 ^ e * w) := by
    rw [← hv]
    have : 2 ^ (j + e) * 2 ^ 2 = 2 ^ (j + 2) * 2 ^ e := by rw [← pow_add, ← pow_add]; ring_nf
    calc 16 * (2 ^ h * w) = 2 ^ h * 2 ^ 4 * w := by ring
      _ = 2 ^ (h + 4) * w := by rw [pow_add]
      _ = 2 ^ (j + e) * 2 ^ 2 * w := by rw [← pow_add]; congr 2; omega
      _ = 2 ^ (j + 2) * (2 ^ e * w) := by rw [this]; ring
  have hle : 32 * (2 ^ e * w) ≤ 2 ^ (j + 2) * (2 ^ e * w) := Nat.mul_le_mul_right _ h32
  have hxB : 2 ^ e * w - 1 < 10 + 144 * k := by
    generalize 2 ^ e * w = A at hA hB hle
    generalize 2 ^ (j + 2) * A = Z at hB hle
    omega
  exact chain.trans (below _ (by omega) hxB)

/-- The landed 50-step bypass is one certificate (`j = 22`). -/
theorem bypass_cert : certOk 22 1095732433970217 50 50 = true := by decide +kernel

/-- The 22 shallowest certificates (all `j = 3`, `p = n ≤ 12`). Their classes are disjoint and
cover `33/1024` of the odd residues `U`, so for every `h` they pay the gate on `33/1024` of
odd `w` (as a 2-adic share). -/
def table : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 147, 8, 8), (3, 79, 9, 9), (3, 211, 9, 9), (3, 499, 10, 10), (3, 595, 10, 10),
   (3, 975, 10, 10), (3, 771, 11, 11), (3, 851, 11, 11), (3, 1167, 11, 11), (3, 1231, 11, 11),
   (3, 1267, 11, 11), (3, 1951, 11, 11), (3, 259, 12, 12), (3, 719, 12, 12), (3, 2031, 12, 12),
   (3, 2387, 12, 12), (3, 2463, 12, 12), (3, 3447, 12, 12), (3, 3699, 12, 12), (3, 3711, 12, 12),
   (3, 3727, 12, 12), (3, 3827, 12, 12)]

theorem table_ok : table.all (fun e => certOk e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide +kernel

/-- **The table pays the gate** on every tower level `h ≥ 230`, whenever `3^(h-1) w` lies in
one of the 22 classes. -/
theorem gate_of_table {h w k : ℕ} (hh : 230 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ table) (hU : (3 ^ (h - 1) * w) % 2 ^ e.2.2.1 = e.2.1)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) := by
  have hok := List.all_eq_true.mp table_ok e he
  have hj : e.1 = 3 := by simp [table] at he; rcases he with h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h <;> simp [h]
  rw [hj] at hok
  exact gate_of_cert hh (le_refl 3) (by omega) hw hv hok (by rw [show h + 2 - 3 = h - 1 by omega]; exact hU) hp below

end CollatzConjecture.TowerMersenneGate
