import Collatz.Community.Ledger.SparseShareOddModulus
import Collatz.Community.Ledger.SparseShare

/-! # A positive share of the sparse set `S` for a class of any odd modulus divisible by 9

Third Lean piece of the plan in findings n-b84188e398 (audit of n-e4409dba00). This is the
counting of `SparseShare` (`live_count`, `class_count`, `sparse_share_height11`, part
lean-ae00542d3a0a) with the modulus `2^8 * 3^11` replaced by `2^8 * M`, `M` odd, `9 ∣ M`,
`M ≤ 2^b`. The construction step is `SparseShareOdd.exists_class_live_odd`. The proofs are the
landed ones with the numerals replaced; `sparse_count` is used unchanged.

`sparse_share_odd_explicit`: for `X ≥ max (51208120046, 2^(3b+14))`,

  `#{c ≤ X : S c} ≤ 18822 * 2^(3b+15) * #{c ≤ X : S c, 4c - 1 ≡ a0 (mod 2^8 M), 4c - 1 ≥ 2^8 M}`.

With `M = 3^334` and `a0` the residue of the class of `TriplingFullHorizonClass.outside_r4_class`
this bounds below the share of `S` on which `outside_r4_step` gives Step. That last composition
is not in this file. No upper bound for any share is proved. -/

namespace CollatzConjecture.SparseShareOdd

open Function FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport
  SparseShare

/-- Live members `n ≥ 2^8 * M` of the class `a0 (mod 2^8 * M)` up to `Z`. -/
def classLive (M a0 Z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter
    (fun n => drops n (n.log2 + 1) n = false ∧ n % (256 * M) = a0 ∧ 256 * M ≤ n)

theorem mem_classLive {M a0 Z n : ℕ} :
    n ∈ classLive M a0 Z ↔
      (1 ≤ n ∧ n ≤ Z) ∧ drops n (n.log2 + 1) n = false ∧ n % (256 * M) = a0 ∧ 256 * M ≤ n := by
  unfold classLive
  rw [Finset.mem_filter, Finset.mem_Icc]

/-- A live `n ≥ 2^D` has a live class member that continues, after eight forced steps, with the
low `log2 n - D` binary digits of `n`. -/
theorem live_lift_odd (M b k D a0 : ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b) (ha : a0 % 256 = 103)
    (hlt : a0 < 256 * M) (hgrow : 2 ^ (k + (b + 1)) ≤ 3 ^ k)
    (n : ℕ) (hl : Live n) (hn : 2 ^ D ≤ n) :
    ∃ t, 2 ^ (n.log2 - D + k) ≤ t ∧ t < 2 * 2 ^ (n.log2 - D + k) ∧
      Live (a0 + 256 * M * t) ∧
      shortcutStep^[8] (a0 + 256 * M * t) ≡ n % 2 ^ (n.log2 - D) [MOD 2 ^ (n.log2 - D)] := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine exists_class_live_odd M b k a0 (n.log2 - D) (n % 2 ^ (n.log2 - D)) hM hb ha hlt hgrow ?_
  intro j _ hjm
  have hbar : 2 ^ j < 2 * 3 ^ shortcutOddCount j n :=
    dyadic_live_prefix_barrier (Nat.log2_self_le hpos.ne') hl (by omega)
  have hmod : n % 2 ^ (n.log2 - D) ≡ n [MOD 2 ^ j] :=
    (Nat.mod_modEq n _).of_dvd (pow_dvd_pow 2 hjm)
  rw [slope_eq_of_modEq hmod, shortcutSlope_eq_three_pow]
  exact hbar

theorem size_aux {M P a0 t W n : ℕ} (hb : M ≤ P) (hlt : a0 < 256 * M) (ht : t < W)
    (hn : 2 * (256 * P * W) ≤ n) : 2 * (a0 + 256 * M * t) < n := by
  have h1 : 256 * M * t + 256 * M ≤ 256 * M * W := by
    have := Nat.mul_le_mul_left (256 * M) (show t + 1 ≤ W by omega)
    rwa [Nat.mul_add, Nat.mul_one] at this
  have h2 : 256 * M * W ≤ 256 * P * W := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
  omega

/-- The class member is less than half of `n`. -/
theorem lift_size_odd {M b k D a0 n t : ℕ} (hb : M ≤ 2 ^ b) (hlt : a0 < 256 * M)
    (hD : D = k + b + 10) (hn : 2 ^ D ≤ n) (ht : t < 2 * 2 ^ (n.log2 - D + k)) :
    2 * (a0 + 256 * M * t) < n := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm : D ≤ n.log2 := (Nat.le_log2 hpos.ne').2 hn
  have hself : 2 ^ n.log2 ≤ n := Nat.log2_self_le hpos.ne'
  obtain ⟨e, he⟩ : ∃ e, n.log2 = e + D := ⟨n.log2 - D, by omega⟩
  rw [he] at hself
  rw [he, Nat.add_sub_cancel] at ht
  have e3 : 2 ^ (e + D) = 2 * (256 * 2 ^ b * (2 * 2 ^ (e + k))) := by
    rw [hD]
    ring
  rw [e3] at hself
  exact size_aux hb hlt ht hself

/-- The top `D + 1` binary digits of `n`. -/
theorem shell_quotient_odd {n D : ℕ} (hn : 2 ^ D ≤ n) :
    n / 2 ^ (n.log2 - D) ∈ Finset.Ico (2 ^ D) (2 ^ (D + 1)) := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm : D ≤ n.log2 := (Nat.le_log2 hpos.ne').2 hn
  have hself : 2 ^ n.log2 ≤ n := Nat.log2_self_le hpos.ne'
  have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  obtain ⟨e, he⟩ : ∃ e, n.log2 = e + D := ⟨n.log2 - D, by omega⟩
  rw [he] at hself hlt
  rw [he, Nat.add_sub_cancel, Finset.mem_Ico]
  have hpe : 0 < 2 ^ e := by positivity
  constructor
  · rw [Nat.le_div_iff_mul_le hpe]
    calc 2 ^ D * 2 ^ e = 2 ^ (e + D) := by rw [pow_add 2 e D, mul_comm]
      _ ≤ n := hself
  · rw [Nat.div_lt_iff_lt_mul hpe]
    calc n < 2 ^ (e + D + 1) := hlt
      _ = 2 ^ (D + 1) * 2 ^ e := by
          rw [show e + D + 1 = e + (D + 1) by omega, pow_add 2 e (D + 1), mul_comm]

/-- The class member remembers the dyadic shell of `n`. -/
theorem level_of_image_odd {M a0 t e k : ℕ} (hMpos : 0 < M)
    (hlo : 2 ^ (e + k) ≤ t) (hhi : t < 2 * 2 ^ (e + k)) :
    ((a0 + 256 * M * t - a0) / (256 * M)).log2 - k = e := by
  have hq : (a0 + 256 * M * t - a0) / (256 * M) = t := by
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left t (by positivity)
  rw [hq]
  have hpow : 0 < 2 ^ (e + k) := by positivity
  have ht0 : t ≠ 0 := by omega
  have h1 : e + k ≤ t.log2 := (Nat.le_log2 ht0).2 hlo
  have h2 : t.log2 < e + k + 1 :=
    (Nat.log2_lt ht0).2 (by rw [pow_succ]; omega)
  omega

/-- **Counting, step 2, for an odd modulus.** Live numbers up to `Y` against live class members
up to `Y / 2`. -/
theorem live_count_odd (M b k D a0 : ℕ) (hM : Odd M) (hb : M ≤ 2 ^ b) (ha : a0 % 256 = 103)
    (hlt : a0 < 256 * M) (hgrow : 2 ^ (k + (b + 1)) ≤ 3 ^ k) (hD : D = k + b + 10) (Y : ℕ) :
    (liveUpTo Y).card ≤ 2 ^ D + 2 ^ D * (classLive M a0 (Y / 2)).card := by
  have hMpos : 0 < M := hM.pos
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ n, Live n → 2 ^ D ≤ n →
      2 ^ (n.log2 - D + k) ≤ F n ∧ F n < 2 * 2 ^ (n.log2 - D + k) ∧
      Live (a0 + 256 * M * F n) ∧
      shortcutStep^[8] (a0 + 256 * M * F n) ≡ n % 2 ^ (n.log2 - D)
        [MOD 2 ^ (n.log2 - D)] := by
    choose! F hF using live_lift_odd M b k D a0 hM hb ha hlt hgrow
    exact ⟨F, hF⟩
  have hbig : ((liveUpTo Y).filter (fun n => 2 ^ D ≤ n)).card ≤
      2 ^ D * (classLive M a0 (Y / 2)).card := by
    have hprod : ((classLive M a0 (Y / 2)) ×ˢ (Finset.Ico (2 ^ D) (2 ^ (D + 1)))).card =
        2 ^ D * (classLive M a0 (Y / 2)).card := by
      rw [Finset.card_product, Nat.card_Ico]
      have h62 : 2 ^ (D + 1) - 2 ^ D = 2 ^ D := by
        rw [pow_succ]
        omega
      rw [h62, mul_comm]
    rw [← hprod]
    have key : ∀ n, n ∈ (liveUpTo Y).filter (fun n => 2 ^ D ≤ n) →
        (2 ^ D ≤ n ∧ n ≤ Y) ∧
        (a0 + 256 * M * F n) ∈ classLive M a0 (Y / 2) ∧
        ((a0 + 256 * M * F n - a0) / (256 * M)).log2 - k = n.log2 - D ∧
        n % 2 ^ (n.log2 - D) =
          shortcutStep^[8] (a0 + 256 * M * F n) % 2 ^ (n.log2 - D) := by
      intro n hn
      obtain ⟨hmem, hnD⟩ := Finset.mem_filter.1 hn
      obtain ⟨⟨h1, hY⟩, hd⟩ := mem_liveUpTo.1 hmem
      have hlive : Live n := (live_iff_drops (by omega)).2 hd
      obtain ⟨hlo, hhi, hL, hmod⟩ := hF n hlive hnD
      have hsz := lift_size_odd hb hlt hD hnD hhi
      have hF1 : 1 ≤ F n := le_trans Nat.one_le_two_pow hlo
      have hbigm : 256 * M ≤ a0 + 256 * M * F n :=
        le_trans (Nat.le_mul_of_pos_right _ hF1) (Nat.le_add_left _ _)
      have hres : (a0 + 256 * M * F n) % (256 * M) = a0 := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hlt
      refine ⟨⟨hnD, hY⟩, mem_classLive.2 ⟨⟨by omega, by omega⟩,
        (live_iff_drops (by omega)).1 hL, hres, hbigm⟩, level_of_image_odd hMpos hlo hhi, ?_⟩
      have h := hmod
      unfold Nat.ModEq at h
      rw [Nat.mod_mod] at h
      exact h.symm
    apply Finset.card_le_card_of_injOn
      (fun n => (a0 + 256 * M * F n, n / 2 ^ (n.log2 - D)))
    · intro n hn
      obtain ⟨⟨hnD, _⟩, hcl, _, _⟩ := key n hn
      show ((a0 + 256 * M * F n, n / 2 ^ (n.log2 - D)) : ℕ × ℕ) ∈
        (classLive M a0 (Y / 2)) ×ˢ (Finset.Ico (2 ^ D) (2 ^ (D + 1)))
      exact Finset.mk_mem_product hcl (shell_quotient_odd hnD)
    · intro n1 hn1 n2 hn2 heq
      obtain ⟨_, _, hl1, hr1⟩ := key n1 hn1
      obtain ⟨_, _, hl2, hr2⟩ := key n2 hn2
      have hb' : a0 + 256 * M * F n1 = a0 + 256 * M * F n2 := congrArg Prod.fst heq
      have hq : n1 / 2 ^ (n1.log2 - D) = n2 / 2 ^ (n2.log2 - D) := congrArg Prod.snd heq
      rw [hb'] at hl1 hr1
      have he : n1.log2 - D = n2.log2 - D := hl1.symm.trans hl2
      rw [he] at hr1 hq
      calc n1 = 2 ^ (n2.log2 - D) * (n1 / 2 ^ (n2.log2 - D)) + n1 % 2 ^ (n2.log2 - D) :=
            (Nat.div_add_mod n1 _).symm
        _ = 2 ^ (n2.log2 - D) * (n2 / 2 ^ (n2.log2 - D)) + n2 % 2 ^ (n2.log2 - D) := by
            rw [hq, hr1, hr2]
        _ = n2 := Nat.div_add_mod n2 _
  have hsub : liveUpTo Y ⊆
      Finset.range (2 ^ D) ∪ (liveUpTo Y).filter (fun n => 2 ^ D ≤ n) := by
    intro n hn
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases h : n < 2 ^ D
    · exact Or.inl h
    · exact Or.inr ⟨hn, not_lt.1 h⟩
  calc (liveUpTo Y).card
      ≤ (Finset.range (2 ^ D) ∪ (liveUpTo Y).filter (fun n => 2 ^ D ≤ n)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (2 ^ D)).card + ((liveUpTo Y).filter (fun n => 2 ^ D ≤ n)).card :=
        Finset.card_union_le _ _
    _ ≤ 2 ^ D + 2 ^ D * (classLive M a0 (Y / 2)).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left hbig _

/-- **Counting, step 3, for an odd modulus divisible by 9.** A live class member `n` with
`n ≡ 103 (mod 2^8)` and `n ≡ 3 (mod 9)` is the source `4 c - 1` of row zero for the sparse
parent `c = (n + 1) / 4`. -/
theorem class_count_odd (M a0 X Z : ℕ) (h9 : 9 ∣ M) (hMpos : 0 < M) (ha : a0 % 256 = 103)
    (ha9 : a0 % 9 = 3) (hZ : Z + 1 ≤ 4 * X) :
    (classLive M a0 Z).card ≤
      ((Finset.Icc 1 X).filter
        (fun c => sparse Nat.size paperRequests c = true ∧
          (4 * c - 1) % (256 * M) = a0 ∧ 256 * M ≤ 4 * c - 1)).card := by
  have key : ∀ n, n ∈ classLive M a0 Z →
      n ≤ Z ∧ drops n (n.log2 + 1) n = false ∧ n % (256 * M) = a0 ∧ 256 * M ≤ n ∧
        n % 256 = 103 ∧ n % 9 = 3 := by
    intro n hn
    obtain ⟨⟨_, hZn⟩, hd, hmod, hbig⟩ := mem_classLive.1 hn
    have h256 : n % 256 = 103 := by
      have := Nat.mod_mod_of_dvd n (dvd_mul_right 256 M)
      rw [hmod, ha] at this
      exact this.symm
    have h9' : n % 9 = 3 := by
      have := Nat.mod_mod_of_dvd n (Dvd.dvd.mul_left h9 256)
      rw [hmod, ha9] at this
      exact this.symm
    exact ⟨hZn, hd, hmod, hbig, h256, h9'⟩
  apply Finset.card_le_card_of_injOn (fun n => (n + 1) / 4)
  · intro n hn
    obtain ⟨hZn, hd, hmod, hbig, h256, h9'⟩ := key n hn
    obtain ⟨M', hM'⟩ := h9
    obtain ⟨t, ht⟩ : ∃ t, n = 615 + 576 * t := ⟨(n - 615) / 576, by omega⟩
    have hc : (n + 1) / 4 = 154 + 144 * t := by omega
    have h4 : 4 * (154 + 144 * t) - 1 = n := by omega
    show (n + 1) / 4 ∈ (Finset.Icc 1 X).filter
      (fun c => sparse Nat.size paperRequests c = true ∧
        (4 * c - 1) % (256 * M) = a0 ∧ 256 * M ≤ 4 * c - 1)
    rw [hc, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_, ?_⟩
    · have hsrc : source (⟨615, 576, 154, 144⟩ : RequestRay) t = n := by
        show 615 + 576 * t = n
        omega
      have hpar : parent (⟨615, 576, 154, 144⟩ : RequestRay) t = 154 + 144 * t := rfl
      rw [sparse_size_eq_log2, ← hpar]
      apply sparse_of_request row_zero_mem (by decide)
      · rw [hpar]
        omega
      · rw [hsrc]
        exact hd
    · rw [h4]
      exact hmod
    · rw [h4]
      exact hbig
  · intro n1 hn1 n2 hn2 heq
    obtain ⟨_, _, _, _, hm1, _⟩ := key n1 hn1
    obtain ⟨_, _, _, _, hm2, _⟩ := key n2 hn2
    have heq' : (n1 + 1) / 4 = (n2 + 1) / 4 := heq
    omega

/-- **A positive share of the sparse set for any class of an odd modulus divisible by 9.**
Let `M` be odd, `9 ∣ M`, `M ≤ 2^b`, `a0 < 2^8 * M`, `a0 ≡ 103 (mod 2^8)`, `a0 ≡ 3 (mod 9)`.
Among the sparse parents `c ≤ X`, at least one in `18822 * 2^(D+1)` has its row-zero source
`4 c - 1` in the class `a0 (mod 2^8 * M)` and at least `2^8 * M`, for every `X` above the paper
threshold and above `2^D`, where `D = k + b + 10` and `2^(k + b + 1) ≤ 3^k`. -/
theorem sparse_share_odd (M b k D a0 : ℕ) (hM : Odd M) (h9 : 9 ∣ M) (hb : M ≤ 2 ^ b)
    (ha : a0 % 256 = 103) (ha9 : a0 % 9 = 3) (hlt : a0 < 256 * M)
    (hgrow : 2 ^ (k + (b + 1)) ≤ 3 ^ k) (hD : D = k + b + 10)
    (X : ℕ) (hX : 51208120046 ≤ X) (hXD : 2 ^ D ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * (2 * 2 ^ D) *
        ((Finset.Icc 1 X).filter
          (fun c => sparse Nat.size paperRequests c = true ∧
            (4 * c - 1) % (256 * M) = a0 ∧ 256 * M ≤ 4 * c - 1)).card := by
  have hMpos : 0 < M := hM.pos
  have hR := sparse_count X hX
  have hC := live_count_odd M b k D a0 hM hb ha hlt hgrow hD (5 * X)
  have hmono : classLive M a0 (5 * X / 2) ⊆ classLive M a0 (4 * X - 1) := by
    intro n hn
    rw [mem_classLive] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  have hCL := Finset.card_le_card hmono
  have hL := class_count_odd M a0 X (4 * X - 1) h9 hMpos ha ha9 (by omega)
  have hw : 0 < (classLive M a0 (4 * X - 1)).card := by
    obtain ⟨t, hlo, hhi, hlive, _⟩ := exists_class_live_odd M b k a0 0 0 hM hb ha hlt hgrow
      (fun j h1 h0 => by omega)
    have e3 : 2 * (256 * 2 ^ b * (2 * 2 ^ (0 + k))) = 2 ^ D := by
      rw [hD]
      ring
    have hsz := size_aux hb hlt hhi (le_of_eq e3)
    have hF1 : 1 ≤ t := le_trans Nat.one_le_two_pow hlo
    have hbigm : 256 * M ≤ a0 + 256 * M * t :=
      le_trans (Nat.le_mul_of_pos_right _ hF1) (Nat.le_add_left _ _)
    have hres : (a0 + 256 * M * t) % (256 * M) = a0 := by
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hlt
    exact Finset.card_pos.2 ⟨a0 + 256 * M * t, mem_classLive.2 ⟨⟨by omega, by omega⟩,
      (live_iff_drops (by omega)).1 hlive, hres, hbigm⟩⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ D := ⟨_, rfl⟩
  rw [← hG] at hC ⊢
  have h1 : G * (classLive M a0 (5 * X / 2)).card ≤ G * (classLive M a0 (4 * X - 1)).card :=
    Nat.mul_le_mul_left _ hCL
  have h2 : G ≤ G * (classLive M a0 (4 * X - 1)).card := Nat.le_mul_of_pos_right _ hw
  have h3 := Nat.mul_le_mul_left G hL
  rw [show ∀ N : ℕ, 18822 * (2 * G) * N = 18822 * (2 * (G * N)) from fun N => by ring]
  omega

/-- The same share at the explicit tail length `2 (b + 2)`: depth `D = 3 b + 14`. -/
theorem sparse_share_odd_explicit (M b a0 : ℕ) (hM : Odd M) (h9 : 9 ∣ M) (hb : M ≤ 2 ^ b)
    (ha : a0 % 256 = 103) (ha9 : a0 % 9 = 3) (hlt : a0 < 256 * M)
    (X : ℕ) (hX : 51208120046 ≤ X) (hXD : 2 ^ (3 * b + 14) ≤ X) :
    ((Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true)).card ≤
      18822 * (2 * 2 ^ (3 * b + 14)) *
        ((Finset.Icc 1 X).filter
          (fun c => sparse Nat.size paperRequests c = true ∧
            (4 * c - 1) % (256 * M) = a0 ∧ 256 * M ≤ 4 * c - 1)).card :=
  sparse_share_odd M b (2 * (b + 2)) (3 * b + 14) a0 hM h9 hb ha ha9 hlt (tail_growth b)
    (by omega) X hX hXD

#print axioms live_count_odd
#print axioms class_count_odd
#print axioms sparse_share_odd
#print axioms sparse_share_odd_explicit

end CollatzConjecture.SparseShareOdd
