import Collatz.Community.Ledger.SparseShareConstruction

/-!
# Live numbers against live members of one class

Second counting step of the share inequality of note n-9044d722f8 (part
lean-ae00542d3a0a). A live `n ≥ 2^61` is sent to a live member `n' < n / 2` of the class
`18464871 (mod 2^8 * 3^11)` (`exists_class_live`). The image remembers the dyadic shell of
`n` and its low `log2 n - 61` binary digits, so `n ↦ (n', top 62 digits of n)` is injective:

  `#{live n ≤ Y} ≤ 2^61 + 2^61 * #{live n' ≤ Y / 2 in the class}`.
-/

namespace CollatzConjecture.SparseShare

open Function FullHorizonOccupancy TriplingOneFamilySparseRequests

/-- Live numbers up to `Y`, by the Boolean test of the ledger. -/
def liveUpTo (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Y).filter (fun n => drops n (n.log2 + 1) n = false)

/-- Live members of the class `18464871 (mod 2^8 * 3^11)` up to `Z`. -/
def classLiveUpTo (Z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter
    (fun n => drops n (n.log2 + 1) n = false ∧ n % 45349632 = 18464871)

theorem mem_liveUpTo {Y n : ℕ} :
    n ∈ liveUpTo Y ↔ (1 ≤ n ∧ n ≤ Y) ∧ drops n (n.log2 + 1) n = false := by
  unfold liveUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_classLiveUpTo {Z n : ℕ} :
    n ∈ classLiveUpTo Z ↔
      (1 ≤ n ∧ n ≤ Z) ∧ drops n (n.log2 + 1) n = false ∧ n % 45349632 = 18464871 := by
  unfold classLiveUpTo
  rw [Finset.mem_filter, Finset.mem_Icc]

/-! ## From a live number to a live member of the class -/

/-- A live `n ≥ 2^61` has a live class member that continues, after eight forced steps,
with the low `log2 n - 61` binary digits of `n`. -/
theorem live_lift (n : ℕ) (hl : Live n) (hn : 2 ^ 61 ≤ n) :
    ∃ t, 2 ^ (n.log2 - 61 + 33) ≤ t ∧ t < 2 * 2 ^ (n.log2 - 61 + 33) ∧
      Live (18464871 + 45349632 * t) ∧
      shortcutStep^[8] (18464871 + 45349632 * t) ≡ n % 2 ^ (n.log2 - 61)
        [MOD 2 ^ (n.log2 - 61)] := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine exists_class_live (n.log2 - 61) (n % 2 ^ (n.log2 - 61)) ?_
  intro j _ hjm
  have hbar : 2 ^ j < 2 * 3 ^ shortcutOddCount j n :=
    dyadic_live_prefix_barrier (Nat.log2_self_le hpos.ne') hl (by omega)
  have hmod : n % 2 ^ (n.log2 - 61) ≡ n [MOD 2 ^ j] :=
    (Nat.mod_modEq n _).of_dvd (pow_dvd_pow 2 hjm)
  rw [slope_eq_of_modEq hmod, shortcutSlope_eq_three_pow]
  exact hbar

/-- The class member is less than half of `n`. -/
theorem lift_size {n t : ℕ} (hn : 2 ^ 61 ≤ n) (ht : t < 2 * 2 ^ (n.log2 - 61 + 33)) :
    2 * (18464871 + 45349632 * t) < n := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm : 61 ≤ n.log2 := (Nat.le_log2 hpos.ne').2 hn
  have hself : 2 ^ n.log2 ≤ n := Nat.log2_self_le hpos.ne'
  obtain ⟨e, he⟩ : ∃ e, n.log2 = e + 61 := ⟨n.log2 - 61, by omega⟩
  rw [he] at hself
  rw [he, Nat.add_sub_cancel] at ht
  obtain ⟨p, hp⟩ : ∃ p, p = 2 ^ e := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by rw [hp]; exact Nat.one_le_two_pow
  have e1 : 2 ^ (e + 33) = p * 8589934592 := by rw [hp, pow_add]; norm_num
  have e2 : 2 ^ (e + 61) = p * 2305843009213693952 := by rw [hp, pow_add]; norm_num
  rw [e1] at ht
  rw [e2] at hself
  omega

/-- The top 62 binary digits of `n`. -/
theorem shell_quotient {n : ℕ} (hn : 2 ^ 61 ≤ n) :
    n / 2 ^ (n.log2 - 61) ∈ Finset.Ico (2 ^ 61) (2 ^ 62) := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hm : 61 ≤ n.log2 := (Nat.le_log2 hpos.ne').2 hn
  have hself : 2 ^ n.log2 ≤ n := Nat.log2_self_le hpos.ne'
  have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  obtain ⟨e, he⟩ : ∃ e, n.log2 = e + 61 := ⟨n.log2 - 61, by omega⟩
  rw [he] at hself hlt
  rw [he, Nat.add_sub_cancel, Finset.mem_Ico]
  have hpe : 0 < 2 ^ e := by positivity
  constructor
  · rw [Nat.le_div_iff_mul_le hpe]
    calc 2 ^ 61 * 2 ^ e = 2 ^ (e + 61) := by rw [pow_add 2 e 61, mul_comm]
      _ ≤ n := hself
  · rw [Nat.div_lt_iff_lt_mul hpe]
    calc n < 2 ^ (e + 61 + 1) := hlt
      _ = 2 ^ 62 * 2 ^ e := by
          rw [show e + 61 + 1 = e + 62 by omega, pow_add 2 e 62, mul_comm]

/-- The class member remembers the dyadic shell of `n`. -/
theorem level_of_image {n t : ℕ}
    (hlo : 2 ^ (n.log2 - 61 + 33) ≤ t) (hhi : t < 2 * 2 ^ (n.log2 - 61 + 33)) :
    ((18464871 + 45349632 * t - 18464871) / 45349632).log2 - 33 = n.log2 - 61 := by
  have hq : (18464871 + 45349632 * t - 18464871) / 45349632 = t := by
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left t (by norm_num)
  rw [hq]
  have hpow : 0 < 2 ^ (n.log2 - 61 + 33) := by positivity
  have ht0 : t ≠ 0 := by omega
  have h1 : n.log2 - 61 + 33 ≤ t.log2 := (Nat.le_log2 ht0).2 hlo
  have h2 : t.log2 < n.log2 - 61 + 33 + 1 :=
    (Nat.log2_lt ht0).2 (by rw [pow_succ]; omega)
  omega

/-- **Counting, step 2.** Live numbers up to `Y` against live class members up to `Y / 2`. -/
theorem live_count (Y : ℕ) :
    (liveUpTo Y).card ≤ 2 ^ 61 + 2 ^ 61 * (classLiveUpTo (Y / 2)).card := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ n, Live n → 2 ^ 61 ≤ n →
      2 ^ (n.log2 - 61 + 33) ≤ F n ∧ F n < 2 * 2 ^ (n.log2 - 61 + 33) ∧
      Live (18464871 + 45349632 * F n) ∧
      shortcutStep^[8] (18464871 + 45349632 * F n) ≡ n % 2 ^ (n.log2 - 61)
        [MOD 2 ^ (n.log2 - 61)] := by
    choose! F hF using live_lift
    exact ⟨F, hF⟩
  have hbig : ((liveUpTo Y).filter (fun n => 2 ^ 61 ≤ n)).card ≤
      2 ^ 61 * (classLiveUpTo (Y / 2)).card := by
    have hprod : ((classLiveUpTo (Y / 2)) ×ˢ (Finset.Ico (2 ^ 61) (2 ^ 62))).card =
        2 ^ 61 * (classLiveUpTo (Y / 2)).card := by
      rw [Finset.card_product, Nat.card_Ico]
      have h62 : 2 ^ 62 - 2 ^ 61 = 2 ^ 61 := by norm_num
      rw [h62, mul_comm]
    rw [← hprod]
    have key : ∀ n, n ∈ (liveUpTo Y).filter (fun n => 2 ^ 61 ≤ n) →
        (2 ^ 61 ≤ n ∧ n ≤ Y) ∧
        (18464871 + 45349632 * F n) ∈ classLiveUpTo (Y / 2) ∧
        ((18464871 + 45349632 * F n - 18464871) / 45349632).log2 - 33 = n.log2 - 61 ∧
        n % 2 ^ (n.log2 - 61) =
          shortcutStep^[8] (18464871 + 45349632 * F n) % 2 ^ (n.log2 - 61) := by
      intro n hn
      obtain ⟨hmem, hn61⟩ := Finset.mem_filter.1 hn
      obtain ⟨⟨h1, hY⟩, hd⟩ := mem_liveUpTo.1 hmem
      have hlive : Live n := (live_iff_drops (by omega)).2 hd
      obtain ⟨hlo, hhi, hL, hmod⟩ := hF n hlive hn61
      have hsz := lift_size hn61 hhi
      refine ⟨⟨hn61, hY⟩, mem_classLiveUpTo.2 ⟨⟨by omega, by omega⟩,
        (live_iff_drops (by omega)).1 hL, by omega⟩, level_of_image hlo hhi, ?_⟩
      have h := hmod
      unfold Nat.ModEq at h
      rw [Nat.mod_mod] at h
      exact h.symm
    apply Finset.card_le_card_of_injOn
      (fun n => (18464871 + 45349632 * F n, n / 2 ^ (n.log2 - 61)))
    · intro n hn
      obtain ⟨⟨hn61, _⟩, hcl, _, _⟩ := key n hn
      show ((18464871 + 45349632 * F n, n / 2 ^ (n.log2 - 61)) : ℕ × ℕ) ∈
        (classLiveUpTo (Y / 2)) ×ˢ (Finset.Ico (2 ^ 61) (2 ^ 62))
      exact Finset.mk_mem_product hcl (shell_quotient hn61)
    · intro n1 hn1 n2 hn2 heq
      obtain ⟨_, _, hl1, hr1⟩ := key n1 hn1
      obtain ⟨_, _, hl2, hr2⟩ := key n2 hn2
      have hb : 18464871 + 45349632 * F n1 = 18464871 + 45349632 * F n2 :=
        congrArg Prod.fst heq
      have hq : n1 / 2 ^ (n1.log2 - 61) = n2 / 2 ^ (n2.log2 - 61) := congrArg Prod.snd heq
      rw [hb] at hl1 hr1
      have he : n1.log2 - 61 = n2.log2 - 61 := hl1.symm.trans hl2
      rw [he] at hr1 hq
      calc n1 = 2 ^ (n2.log2 - 61) * (n1 / 2 ^ (n2.log2 - 61)) + n1 % 2 ^ (n2.log2 - 61) :=
            (Nat.div_add_mod n1 _).symm
        _ = 2 ^ (n2.log2 - 61) * (n2 / 2 ^ (n2.log2 - 61)) + n2 % 2 ^ (n2.log2 - 61) := by
            rw [hq, hr1, hr2]
        _ = n2 := Nat.div_add_mod n2 _
  have hsub : liveUpTo Y ⊆
      Finset.range (2 ^ 61) ∪ (liveUpTo Y).filter (fun n => 2 ^ 61 ≤ n) := by
    intro n hn
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases h : n < 2 ^ 61
    · exact Or.inl h
    · exact Or.inr ⟨hn, not_lt.1 h⟩
  calc (liveUpTo Y).card
      ≤ (Finset.range (2 ^ 61) ∪ (liveUpTo Y).filter (fun n => 2 ^ 61 ≤ n)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (2 ^ 61)).card + ((liveUpTo Y).filter (fun n => 2 ^ 61 ≤ n)).card :=
        Finset.card_union_le _ _
    _ ≤ 2 ^ 61 + 2 ^ 61 * (classLiveUpTo (Y / 2)).card := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left hbig _

#print axioms live_count

end CollatzConjecture.SparseShare
