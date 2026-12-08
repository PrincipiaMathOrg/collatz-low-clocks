import Collatz.Ledger.ShortcutOddCountMoment
import Collatz.Ledger.ShortcutBlockTransport

/-!
# Arbitrary parity cylinders and joint finite residue transport

The code is a complete finite parity word, with no all-odd restriction.
CRT realizes each word in every odd-modulus progression. The transport
statements preserve both residue labels through a prescribed finite horizon.
-/

/-!
# Exact finite shortcut parity cylinders
A parity word records the actual shortcut orbit's residues modulo two.
-/ 

namespace CollatzConjecture.ParityCylinder

open Function

/-- The first H actual parity decisions, with zero denoting even. -/
def parityCode (H n : ℕ) : Fin H → Fin 2 :=
  fun j => ⟨shortcutStep^[j.val] n % 2, Nat.mod_lt _ (by decide)⟩

theorem parityCode_add_pow (H n q : ℕ) :
    parityCode H (n + 2 ^ H * q) = parityCode H n := by
  funext j
  apply Fin.ext
  change shortcutStep^[j.val] (n + 2 ^ H * q) % 2 = shortcutStep^[j.val] n % 2
  let d := H - j.val - 1
  have hH : H = j.val + (d + 1) := by dsimp [d]; omega
  have hpow : (2 : ℕ) ^ H = 2 ^ j.val * (2 * 2 ^ d) := by
    calc
      (2 : ℕ) ^ H = 2 ^ (j.val + (d + 1)) := congrArg (fun z : ℕ => 2 ^ z) hH
      _ = _ := by rw [pow_add, pow_succ]; ring
  rw [hpow, Nat.mul_assoc, shortcutIterate_add_pow]
  rw [show shortcutSlope j.val n * (2 * 2 ^ d * q) =
    2 * (shortcutSlope j.val n * (2 ^ d * q)) by ring]
  omega

theorem parityCode_mod_pow (H n : ℕ) :
    parityCode H (n % 2 ^ H) = parityCode H n := by
  have h := parityCode_add_pow H (n % 2 ^ H) (n / 2 ^ H)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem parityCode_tail {H n m : ℕ}
    (h : parityCode (H + 1) n = parityCode (H + 1) m) :
    parityCode H (shortcutStep n) = parityCode H (shortcutStep m) := by
  funext j
  have hj := congrArg (fun g : Fin (H + 1) → Fin 2 => g ⟨j.val + 1, by omega⟩) h
  simpa only [parityCode, iterate_succ_apply] using hj

/-- A complete parity code identifies exactly one initial dyadic residue. -/
theorem parityCode_residue_injective (H : ℕ) :
    Function.Injective (fun n : Fin (2 ^ H) => parityCode H n.val) := by
  induction H with
  | zero =>
    intro n m _
    apply Fin.ext
    have hn : n.val < 1 := n.isLt
    have hm : m.val < 1 := m.isLt
    omega
  | succ H ih =>
    intro n m hcode
    apply Fin.ext
    have hbit : n.val % 2 = m.val % 2 := by
      have hzero := congrArg
        (fun g : Fin (H + 1) → Fin 2 => (g ⟨0, by omega⟩).val) hcode
      simpa only [parityCode, iterate_zero, id_eq] using hzero
    have htail := parityCode_tail hcode
    let nr : Fin (2 ^ H) :=
      ⟨shortcutStep n.val % 2 ^ H, Nat.mod_lt _ (by positivity)⟩
    let mr : Fin (2 ^ H) :=
      ⟨shortcutStep m.val % 2 ^ H, Nat.mod_lt _ (by positivity)⟩
    have hred : nr = mr := ih (by
      change parityCode H (shortcutStep n.val % 2 ^ H) =
        parityCode H (shortcutStep m.val % 2 ^ H)
      rw [parityCode_mod_pow, parityCode_mod_pow]
      exact htail)
    have hmod : shortcutStep n.val % 2 ^ H = shortcutStep m.val % 2 ^ H :=
      congrArg Fin.val hred
    have hnHalf : n.val / 2 < 2 ^ H := by
      have hn : n.val < 2 ^ H * 2 := by simpa only [pow_succ] using n.isLt
      omega
    have hmHalf : m.val / 2 < 2 ^ H := by
      have hm : m.val < 2 ^ H * 2 := by simpa only [pow_succ] using m.isLt
      omega
    by_cases hen : Even n.val
    · have hem : Even m.val := by
        rw [Nat.even_iff] at hen ⊢
        omega
      have hTn : shortcutStep n.val = n.val / 2 := by simp [shortcutStep, hen]
      have hTm : shortcutStep m.val = m.val / 2 := by simp [shortcutStep, hem]
      rw [hTn, hTm, Nat.mod_eq_of_lt hnHalf, Nat.mod_eq_of_lt hmHalf] at hmod
      omega
    · have hem : ¬Even m.val := by
        rw [Nat.even_iff] at hen ⊢
        omega
      have hTn : shortcutStep n.val = 3 * (n.val / 2) + 2 := by
        rw [shortcutStep, ite_eq_right hen]
        rw [Nat.even_iff] at hen
        omega
      have hTm : shortcutStep m.val = 3 * (m.val / 2) + 2 := by
        rw [shortcutStep, ite_eq_right hem]
        rw [Nat.even_iff] at hem
        omega
      have hlinear : Nat.ModEq (2 ^ H) (3 * (n.val / 2) + 2) (3 * (m.val / 2) + 2) := by
        simpa only [Nat.ModEq, hTn, hTm] using hmod
      have hcop : Nat.Coprime (2 ^ H) 3 :=
        (show Nat.Coprime 2 3 by decide).pow_left H
      have hhalf : Nat.ModEq (2 ^ H) (n.val / 2) (m.val / 2) :=
        (Nat.ModEq.add_right_cancel' 2 hlinear).cancel_left_of_coprime hcop
      have hhalfEq : n.val / 2 = m.val / 2 := by
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt hnHalf, Nat.mod_eq_of_lt hmHalf] using hhalf
      omega

/-- Every parity word is realized by an initial dyadic residue. -/
theorem parityCode_residue_surjective (H : ℕ) :
    Function.Surjective (fun n : Fin (2 ^ H) => parityCode H n.val) := by
  classical
  let f := fun n : Fin (2 ^ H) => parityCode H n.val
  have hi : Function.Injective f := parityCode_residue_injective H
  have himg : (Finset.univ.image f).card = Fintype.card (Fin H → Fin 2) := by
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
    simp
  have hall : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp only [himg, Finset.card_univ]
    exact le_rfl
  intro w
  have hw : w ∈ Finset.univ.image f := by rw [hall]; simp
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hw
  exact ⟨r, hr⟩

theorem parityCode_residue_bijective (H : ℕ) :
    Function.Bijective (fun n : Fin (2 ^ H) => parityCode H n.val) :=
  ⟨parityCode_residue_injective H, parityCode_residue_surjective H⟩

theorem exists_unique_parity_residue (H : ℕ) (w : Fin H → Fin 2) :
    ∃! r : Fin (2 ^ H), parityCode H r.val = w := by
  obtain ⟨r, hr⟩ := parityCode_residue_surjective H w
  refine ⟨r, hr, fun s hs => ?_⟩
  exact parityCode_residue_injective H (hs.trans hr.symm)

/-- A parity cylinder consists exactly of the naturals in its unique class. -/
theorem parityCode_eq_iff_mod_eq (H : ℕ) (w : Fin H → Fin 2)
    (r : Fin (2 ^ H)) (hr : parityCode H r.val = w) (n : ℕ) :
    parityCode H n = w ↔ n % 2 ^ H = r.val := by
  constructor
  · intro hn
    let nr : Fin (2 ^ H) := ⟨n % 2 ^ H, Nat.mod_lt _ (by positivity)⟩
    have hnr : parityCode H nr.val = w :=
      (parityCode_mod_pow H n).trans hn
    exact congrArg Fin.val (parityCode_residue_injective H (hnr.trans hr.symm))
  · intro hn
    calc
      parityCode H n = parityCode H (n % 2 ^ H) := (parityCode_mod_pow H n).symm
      _ = parityCode H r.val := congrArg (parityCode H) hn
      _ = w := hr


/-- A parity cylinder meets every odd-modulus progression in a controlled interval. -/
theorem exists_parityWord_in_odd_progression (H : ℕ) (w : Fin H → Fin 2)
    (m a : ℕ) (hmOdd : Odd m) (hmpos : 0 < m) :
    ∃ n : ℕ, m * 2 ^ H ≤ n ∧ n < 2 * m * 2 ^ H ∧
      n % m = a % m ∧ parityCode H n = w := by
  obtain ⟨r, hr⟩ := parityCode_residue_surjective H w
  have hc : Nat.Coprime ((2 : ℕ) ^ H) m :=
    (Nat.coprime_two_left.mpr hmOdd).pow_left H
  let c := Nat.chineseRemainder hc r.val a
  let M := m * 2 ^ H
  have hclt : (c : ℕ) < M := by
    simpa only [M, Nat.mul_comm] using
      Nat.chineseRemainder_lt_mul hc r.val a (by positivity) hmpos.ne'
  have hcr : (c : ℕ) % 2 ^ H = r.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt r.isLt] using c.property.1
  have hca : (c : ℕ) % m = a % m := c.property.2
  let n := (c : ℕ) + M
  have hnmod : n % m = a % m := by
    dsimp only [n, M]
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod,
      add_zero, Nat.mod_mod] using hca
  have hnr : n % 2 ^ H = r.val := by
    dsimp only [n, M]
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod,
      add_zero, Nat.mod_mod] using hcr
  refine ⟨n, ?_, ?_, hnmod, (parityCode_eq_iff_mod_eq H w r hr n).2 hnr⟩
  · dsimp only [n, M]
    omega
  · have he : 2 * m * 2 ^ H = 2 * M := by dsimp [M]; ring
    rw [he]
    dsimp only [n]
    omega

/-- The same cylinder and odd progression contain arbitrarily large positive starts. -/
theorem exists_large_parityWord_in_odd_progression (H : ℕ) (w : Fin H → Fin 2)
    (m a B : ℕ) (hmOdd : Odd m) (hmpos : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ B ≤ n ∧ n % m = a % m ∧ parityCode H n = w := by
  obtain ⟨n₀, hlo, _, hmod₀, hcode₀⟩ :=
    exists_parityWord_in_odd_progression H w m a hmOdd hmpos
  let n := n₀ + 2 ^ H * (m * B)
  have hpos₀ : 0 < n₀ := lt_of_lt_of_le (by positivity : 0 < m * 2 ^ H) hlo
  have hlarge : B ≤ n := by
    have hB : B ≤ (2 ^ H * m) * B :=
      Nat.le_mul_of_pos_left B (by positivity)
    change B ≤ n₀ + 2 ^ H * (m * B)
    rw [show 2 ^ H * (m * B) = (2 ^ H * m) * B by ring]
    omega
  have hnmod : n % m = a % m := by
    dsimp only [n]
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, mul_zero,
      Nat.zero_mod, add_zero, Nat.mod_mod] using hmod₀
  refine ⟨n, by dsimp [n]; omega, hlarge, hnmod, ?_⟩
  exact (parityCode_add_pow H n₀ (m * B)).trans hcode₀

end CollatzConjecture.ParityCylinder

namespace CollatzConjecture.ParityCylinder

open Function

/-- Finite shortcut transport loses one binary precision bit per clock.
No positivity or oddness assumption on m is needed for this implication. -/
theorem shortcut_trace_modEq {m K H n n' j : ℕ}
    (h : Nat.ModEq (m * 2 ^ (K + H)) n n') (hj : j ≤ H) :
    Nat.ModEq (m * 2 ^ (K + H - j))
      (shortcutStep^[j] n) (shortcutStep^[j] n') := by
  let M := m * 2 ^ (K + H)
  let C := m * 2 ^ (K + H - j)
  let r := n % M
  have hjL : j ≤ K + H := by omega
  have hpow : (2 : ℕ) ^ (K + H) = 2 ^ j * 2 ^ (K + H - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor : M = 2 ^ j * C := by
    dsimp [M, C]
    rw [hpow]
    ring
  have hn : n = r + 2 ^ j * (C * (n / M)) := by
    calc
      n = r + M * (n / M) := (Nat.mod_add_div n M).symm
      _ = r + (2 ^ j * C) * (n / M) :=
        congrArg (fun q : ℕ => r + q * (n / M)) hfactor
      _ = _ := by ring
  have hr : n' % M = r := h.symm
  have hn' : n' = r + 2 ^ j * (C * (n' / M)) := by
    calc
      n' = n' % M + M * (n' / M) := (Nat.mod_add_div n' M).symm
      _ = r + M * (n' / M) := by rw [hr]
      _ = r + (2 ^ j * C) * (n' / M) :=
        congrArg (fun q : ℕ => r + q * (n' / M)) hfactor
      _ = _ := by ring
  change Nat.ModEq C (shortcutStep^[j] n) (shortcutStep^[j] n')
  rw [hn, hn', shortcutIterate_add_pow, shortcutIterate_add_pow]
  simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]

/-- The full trace keeps both requested source residue labels. -/
theorem shortcut_trace_joint_residues {m K H n n' j : ℕ}
    (h : Nat.ModEq (m * 2 ^ (K + H)) n n') (hj : j ≤ H) :
    Nat.ModEq m (shortcutStep^[j] n) (shortcutStep^[j] n') ∧
      Nat.ModEq (2 ^ K) (shortcutStep^[j] n) (shortcutStep^[j] n') := by
  have ht := shortcut_trace_modEq h hj
  have hmdiv : m ∣ m * 2 ^ (K + H - j) := ⟨_, rfl⟩
  have hKdiv : 2 ^ K ∣ m * 2 ^ (K + H - j) := by
    refine ⟨m * 2 ^ (H - j), ?_⟩
    rw [show K + H - j = K + (H - j) by omega, pow_add]
    ring
  exact ⟨ht.of_dvd hmdiv, ht.of_dvd hKdiv⟩

end CollatzConjecture.ParityCylinder
