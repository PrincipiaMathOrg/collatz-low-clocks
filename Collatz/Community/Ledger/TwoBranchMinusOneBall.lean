import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.CatalanFreeKernel

/-!
# The −1 ball of inverse gap words (Two branches A, n-20576686e0)

@ryansandford's note n-20576686e0 (part m-baf45dc8b1e9 of n-a3364890cb) shows that the word-density
hypothesis `H_dens` of n-925a6548a4 cannot hold with a polynomial factor over all residues. Its exact
input is the **ball average theorem** (§2):

  for `0 ≤ k < D ≤ s`, `max_z F_D(s,z) ≥ 3^k * C(s-k-1, D-k-1) / C(s-1, D-1)`,

where `F_D(s,z)` is the number `N(s,D,z)` of gap words (length `D`, gaps `≥ 1`, total `s`) whose
residue `R(h) = Σ 3^(i-1) 2^(-s_i)` is `z` mod `3^D`, divided by the average `C(s-1,D-1)/3^D`.

The note reads `h` backward from the target. Here words are read forward, as in the core
`CollatzConjecture.wordNumerator`: for the forward word `w = h.reverse`, `R(h) = 2^(-s) wordNumerator w`,
so `R(h) = z` becomes `wordNumerator w ≡ 2^s z [MOD 3^D]` (`count`). The "first `k` gaps equal to `1`"
of the note are the last `k` forward gaps.

* `mem_words`, `card_words`: the gap words are counted by `C(s-1, D-1)`.
* `wordNumerator_ones`, `ones_suffix`: a word ending in `k` ones satisfies
  `wordNumerator w + 2^s = 3^k * (...)`, i.e. its residue lies in the ball `z ≡ -1 (mod 3^k)`.
* `sum_count`: the counts over `z < 3^D` add up to `C(s-1, D-1)`, so `F` is the ratio to the average.
* `exists_heavy_ball`, `ball_average_le_F`: the ball average theorem, with the heavy residue in the
  `-1` ball.
* `affineWord_counted`: every actual word (core `AffineWord w x y`, start `x`, target `y`) is counted
  at its target `y`.
-/

namespace TwoBranchMinusOneBall

open Finset CollatzConjecture

/-- Gap words of length `D` with total `s` and all gaps `≥ 1`. The first gap is `s - i`, where
`i < s` is the total of the rest. -/
def words : ℕ → ℕ → Finset (List ℕ)
  | 0, s => if s = 0 then {[]} else ∅
  | D + 1, s => (range s).biUnion fun i => (words D i).image (List.cons (s - i))

theorem words_zero (s : ℕ) : words 0 s = if s = 0 then {[]} else ∅ := rfl

theorem words_succ (D s : ℕ) :
    words (D + 1) s = (range s).biUnion fun i => (words D i).image (List.cons (s - i)) := rfl

theorem mem_words {D s : ℕ} {w : List ℕ} :
    w ∈ words D s ↔ w.length = D ∧ w.sum = s ∧ ∀ a ∈ w, 1 ≤ a := by
  induction D generalizing s w with
  | zero =>
      rw [words_zero]
      cases w with
      | nil => by_cases hs : s = 0 <;> simp [hs, eq_comm]
      | cons a t => by_cases hs : s = 0 <;> simp [hs]
  | succ D ih =>
      rw [words_succ]
      cases w with
      | nil => simp
      | cons a t =>
          simp only [mem_biUnion, mem_range, mem_image, List.length_cons, List.sum_cons,
            List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨i, hi, t', ht', he⟩
            obtain ⟨h1, h2⟩ := List.cons.inj he
            subst h2
            obtain ⟨l1, l2, l3⟩ := ih.1 ht'
            exact ⟨by omega, by omega, by omega, l3⟩
          · rintro ⟨hl, hs, ha, ht⟩
            exact ⟨t.sum, by omega, t, ih.2 ⟨by omega, rfl, ht⟩, by rw [List.cons.injEq]; exact ⟨by omega, rfl⟩⟩

theorem card_words_zero (s : ℕ) : (words 0 s).card = if s = 0 then 1 else 0 := by
  rw [words_zero]
  by_cases hs : s = 0 <;> simp [hs]

theorem card_words_succ (D s : ℕ) :
    (words (D + 1) s).card = ∑ i ∈ range s, (words D i).card := by
  rw [words_succ, card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (List.cons_injective)
  · intro i hi j hj hij
    rw [Function.onFun, disjoint_left]
    intro w hwi hwj
    obtain ⟨t, -, rfl⟩ := mem_image.1 hwi
    obtain ⟨t', -, he⟩ := mem_image.1 hwj
    have h1 := (List.cons.inj he).1
    simp only [coe_range, Set.mem_Iio] at hi hj
    omega

theorem card_words_succ_zero (D : ℕ) : (words (D + 1) 0).card = 0 := by
  rw [card_words_succ]; simp

/-- The gap words are counted by `C(s-1, D-1)`. -/
theorem card_words (D s : ℕ) : (words (D + 1) (s + 1)).card = s.choose D := by
  induction D generalizing s with
  | zero =>
      rw [card_words_succ, sum_range_succ']
      simp [card_words_zero]
  | succ D ih =>
      rw [card_words_succ, sum_range_succ', card_words_succ_zero, add_zero]
      simp_rw [ih]
      exact CatalanFreeKernel.sum_range_choose_hockey D s

theorem wn_nil : wordNumerator [] = 0 := rfl

theorem wn_cons (a : ℕ) (w : List ℕ) :
    wordNumerator (a :: w) = 3 ^ w.length + 2 ^ a * wordNumerator w := rfl

/-- The all-ones word has root `-1`: `wordNumerator 1^k + 2^k = 3^k`. -/
theorem wordNumerator_ones : ∀ k, wordNumerator (List.replicate k 1) + 2 ^ k = 3 ^ k
  | 0 => by rw [List.replicate_zero, wn_nil]; rfl
  | k + 1 => by
      have h := wordNumerator_ones k
      rw [List.replicate_succ, wn_cons, List.length_replicate, pow_one, pow_succ, pow_succ]
      omega

/-- A word ending in `k` ones has residue in the `-1` ball mod `3^k`. -/
theorem ones_suffix (t : List ℕ) (k : ℕ) :
    wordNumerator (t ++ List.replicate k 1) + 2 ^ (t ++ List.replicate k 1).sum =
      3 ^ k * (wordNumerator t + 2 ^ t.sum) := by
  rw [wordNumerator_append, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
    List.length_replicate, pow_add]
  have h := wordNumerator_ones k
  calc 3 ^ k * wordNumerator t + 2 ^ t.sum * wordNumerator (List.replicate k 1) + 2 ^ t.sum * 2 ^ k
      = 3 ^ k * wordNumerator t + 2 ^ t.sum * (wordNumerator (List.replicate k 1) + 2 ^ k) := by
        ring
    _ = _ := by rw [h]; ring

/-- `N(s,D,z)` of n-20576686e0: gap words of length `D` and total `s` whose residue is `z`. -/
def count (D s z : ℕ) : ℕ :=
  ((words D s).filter fun w => wordNumerator w ≡ 2 ^ s * z [MOD 3 ^ D]).card

/-- `F_D(s,z)`: the count over its average `C(s-1, D-1) / 3^D`. -/
def F (D s z : ℕ) : ℚ := count D s z / ((s - 1).choose (D - 1) / 3 ^ D)

theorem exists_inv (s D : ℕ) : ∃ u, 2 ^ s * u ≡ 1 [MOD 3 ^ D] := by
  have hc : Nat.Coprime (2 ^ s) (3 ^ D) := Nat.Coprime.pow s D (by norm_num)
  have ht : 0 < Nat.totient (3 ^ D) := Nat.totient_pos.2 (by positivity)
  refine ⟨(2 ^ s) ^ (Nat.totient (3 ^ D) - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel ht]
  exact Nat.ModEq.pow_totient hc

/-- The counts over all residues `z < 3^D` add up to `C(s-1, D-1)`. -/
theorem sum_count {D s : ℕ} (hD : 1 ≤ D) (hs : 1 ≤ s) :
    ∑ z ∈ range (3 ^ D), count D s z = (s - 1).choose (D - 1) := by
  obtain ⟨u, hu⟩ := exists_inv s D
  have hpos : 0 < 3 ^ D := by positivity
  have e : ∑ z ∈ range (3 ^ D), count D s z =
      ∑ r ∈ range (3 ^ D), ((words D s).filter fun w => wordNumerator w % 3 ^ D = r).card := by
    apply sum_nbij' (fun z => 2 ^ s * z % 3 ^ D) (fun r => u * r % 3 ^ D)
    · intro z _; exact mem_range.2 (Nat.mod_lt _ hpos)
    · intro r _; exact mem_range.2 (Nat.mod_lt _ hpos)
    · intro z hz
      rw [mem_range] at hz
      have : u * (2 ^ s * z % 3 ^ D) ≡ z [MOD 3 ^ D] := by
        calc u * (2 ^ s * z % 3 ^ D) ≡ u * (2 ^ s * z) [MOD 3 ^ D] :=
              (Nat.mod_modEq _ _).mul_left _
          _ = (2 ^ s * u) * z := by ring
          _ ≡ 1 * z [MOD 3 ^ D] := hu.mul_right _
          _ = z := one_mul z
      show u * (2 ^ s * z % 3 ^ D) % 3 ^ D = z
      rw [this, Nat.mod_eq_of_lt hz]
    · intro r hr
      rw [mem_range] at hr
      have : 2 ^ s * (u * r % 3 ^ D) ≡ r [MOD 3 ^ D] := by
        calc 2 ^ s * (u * r % 3 ^ D) ≡ 2 ^ s * (u * r) [MOD 3 ^ D] :=
              (Nat.mod_modEq _ _).mul_left _
          _ = (2 ^ s * u) * r := by ring
          _ ≡ 1 * r [MOD 3 ^ D] := hu.mul_right _
          _ = r := one_mul r
      show 2 ^ s * (u * r % 3 ^ D) % 3 ^ D = r
      rw [this, Nat.mod_eq_of_lt hr]
    · intro z _
      rfl
  rw [e, ← card_eq_sum_card_fiberwise (fun w _ => mem_range.2 (Nat.mod_lt _ hpos))]
  obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [card_words]
  rfl

/-- **Ball average theorem of n-20576686e0 (§2).** For `k < D ≤ s` some residue `z` in the `-1`
ball mod `3^k` carries at least `3^k C(s-k-1, D-k-1)` words per `3^D`. -/
theorem exists_heavy_ball {D s k : ℕ} (hkD : k < D) (hDs : D ≤ s) :
    ∃ z < 3 ^ D, 3 ^ k ∣ z + 1 ∧
      3 ^ k * (s - k - 1).choose (D - k - 1) ≤ 3 ^ D * count D s z := by
  have hpos : 0 < 3 ^ D := by positivity
  set P := (words (D - k) (s - k)).image (fun t => t ++ List.replicate k 1) with hP
  have hPw : P ⊆ words D s := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
    obtain ⟨h1, h2, h3⟩ := mem_words.1 ht
    refine mem_words.2 ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate]; omega
    · rw [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]; omega
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact h3 a ha
      · rw [List.eq_of_mem_replicate ha]
  have hcardP : P.card = (s - k - 1).choose (D - k - 1) := by
    rw [hP, card_image_of_injective _ (fun a b h => List.append_cancel_right h)]
    obtain ⟨D', hD'⟩ : ∃ D', D - k = D' + 1 := ⟨D - k - 1, by omega⟩
    obtain ⟨s', hs'⟩ : ∃ s', s - k = s' + 1 := ⟨s - k - 1, by omega⟩
    rw [hD', hs', card_words, Nat.add_sub_cancel, Nat.add_sub_cancel]
  set B := (range (3 ^ D)).filter (fun r => 3 ^ k ∣ r + 2 ^ s) with hB
  have hBcard : B.card ≤ 3 ^ (D - k) := by
    have h : B.card ≤ (range (3 ^ (D - k))).card := by
      apply card_le_card_of_injOn (fun r => r / 3 ^ k)
      · intro r hr
        rw [hB, mem_coe, mem_filter, mem_range] at hr
        rw [mem_coe, mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
          Nat.sub_add_cancel hkD.le]
        exact hr.1
      · intro r hr r' hr' h
        rw [hB, mem_coe, mem_filter] at hr hr'
        have hm : r % 3 ^ k = r' % 3 ^ k := by
          have : r + 2 ^ s ≡ r' + 2 ^ s [MOD 3 ^ k] := by
            exact (Nat.modEq_zero_iff_dvd.2 hr.2).trans (Nat.modEq_zero_iff_dvd.2 hr'.2).symm
          exact Nat.ModEq.add_right_cancel' (2 ^ s) this
        calc r = 3 ^ k * (r / 3 ^ k) + r % 3 ^ k := (Nat.div_add_mod r _).symm
          _ = 3 ^ k * (r' / 3 ^ k) + r' % 3 ^ k := by rw [show r / 3 ^ k = r' / 3 ^ k from h, hm]
          _ = r' := Nat.div_add_mod r' _
    simpa using h
  have hmaps : ∀ w ∈ P, wordNumerator w % 3 ^ D ∈ B := by
    intro w hw
    have hws := (mem_words.1 (hPw hw)).2.1
    obtain ⟨t, -, rfl⟩ := mem_image.1 hw
    rw [hB, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hpos, ?_⟩
    have h1 : 3 ^ k ∣ wordNumerator (t ++ List.replicate k 1) + 2 ^ s := by
      rw [← hws, ones_suffix]; exact dvd_mul_right _ _
    have h2 : wordNumerator (t ++ List.replicate k 1) % 3 ^ D + 2 ^ s ≡
        wordNumerator (t ++ List.replicate k 1) + 2 ^ s [MOD 3 ^ k] :=
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 hkD.le) (Nat.mod_modEq _ _)).add_right _
    exact (h2.dvd_iff dvd_rfl).2 h1
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · have h1 : 1 ≤ 3 ^ D := Nat.one_le_pow _ _ (by norm_num)
    refine ⟨3 ^ D - 1, by omega, ?_, ?_⟩
    · rw [Nat.sub_add_cancel h1]; exact pow_dvd_pow 3 hkD.le
    · rw [← hcardP, hPe, card_empty, mul_zero]; exact Nat.zero_le _
  · obtain ⟨w0, hw0⟩ := hPne
    have hBne : B.Nonempty := ⟨_, hmaps w0 hw0⟩
    have hsum : ∑ r ∈ B, P.card ≤
        ∑ r ∈ B, B.card * (P.filter fun w => wordNumerator w % 3 ^ D = r).card := by
      rw [← mul_sum, ← card_eq_sum_card_fiberwise hmaps, sum_const, smul_eq_mul]
    obtain ⟨r, hrB, hr⟩ := exists_le_of_sum_le hBne hsum
    have hr' := hrB
    rw [hB, mem_filter, mem_range] at hr'
    obtain ⟨u, hu⟩ := exists_inv s D
    have h2z : 2 ^ s * (u * r % 3 ^ D) ≡ r [MOD 3 ^ D] := by
      calc 2 ^ s * (u * r % 3 ^ D) ≡ 2 ^ s * (u * r) [MOD 3 ^ D] :=
            (Nat.mod_modEq _ _).mul_left _
        _ = (2 ^ s * u) * r := by ring
        _ ≡ 1 * r [MOD 3 ^ D] := hu.mul_right _
        _ = r := one_mul r
    refine ⟨u * r % 3 ^ D, Nat.mod_lt _ hpos, ?_, ?_⟩
    · have h3 : 2 ^ s * (u * r % 3 ^ D + 1) ≡ r + 2 ^ s [MOD 3 ^ D] := by
        rw [mul_add, mul_one]; exact h2z.add_right _
      have h4 : 3 ^ k ∣ 2 ^ s * (u * r % 3 ^ D + 1) :=
        (h3.dvd_iff (pow_dvd_pow 3 hkD.le)).2 hr'.2
      exact (Nat.Coprime.pow k s (by norm_num : Nat.Coprime 3 2)).dvd_of_dvd_mul_left h4
    · have hfib : (P.filter fun w => wordNumerator w % 3 ^ D = r).card ≤ count D s (u * r % 3 ^ D) := by
        apply card_le_card
        intro w hw
        rw [mem_filter] at hw ⊢
        refine ⟨hPw hw.1, ?_⟩
        show wordNumerator w % 3 ^ D = 2 ^ s * (u * r % 3 ^ D) % 3 ^ D
        rw [hw.2, h2z, Nat.mod_eq_of_lt hr'.1]
      have hmain : P.card ≤ 3 ^ (D - k) * count D s (u * r % 3 ^ D) :=
        hr.trans (Nat.mul_le_mul hBcard hfib)
      calc 3 ^ k * (s - k - 1).choose (D - k - 1) = 3 ^ k * P.card := by rw [hcardP]
        _ ≤ 3 ^ k * (3 ^ (D - k) * count D s (u * r % 3 ^ D)) := Nat.mul_le_mul le_rfl hmain
        _ = 3 ^ D * count D s (u * r % 3 ^ D) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hkD.le]

/-- The ball average theorem in the note's normalization:
`F_D(s,z) ≥ 3^k C(s-k-1, D-k-1) / C(s-1, D-1)` for some `z ≡ -1 (mod 3^k)`. -/
theorem ball_average_le_F {D s k : ℕ} (hkD : k < D) (hDs : D ≤ s) :
    ∃ z < 3 ^ D, 3 ^ k ∣ z + 1 ∧
      ((3 ^ k * (s - k - 1).choose (D - k - 1) : ℕ) : ℚ) / (s - 1).choose (D - 1) ≤ F D s z := by
  obtain ⟨z, hz, hdz, hle⟩ := exists_heavy_ball hkD hDs
  refine ⟨z, hz, hdz, ?_⟩
  have hC : (0 : ℚ) < (s - 1).choose (D - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hle' : ((3 ^ k * (s - k - 1).choose (D - k - 1) : ℕ) : ℚ) ≤ (count D s z : ℚ) * 3 ^ D := by
    have h2 : 3 ^ k * (s - k - 1).choose (D - k - 1) ≤ count D s z * 3 ^ D :=
      hle.trans_eq (mul_comm _ _)
    exact_mod_cast h2
  rw [F, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right hle' hC.le

/-- Every actual forward word (core `AffineWord w x y`) is counted at its target `y`. -/
theorem affineWord_counted {w : List ℕ} {x y : ℕ} (h : AffineWord w x y) :
    wordNumerator w ≡ 2 ^ w.sum * y [MOD 3 ^ w.length] := by
  rw [affineWord_formula h]
  have := ((Nat.modEq_zero_iff_dvd.2 (dvd_mul_right (3 ^ w.length) x)).add_right
    (wordNumerator w)).symm
  rwa [zero_add] at this

end TwoBranchMinusOneBall

#print axioms TwoBranchMinusOneBall.card_words
#print axioms TwoBranchMinusOneBall.ones_suffix
#print axioms TwoBranchMinusOneBall.sum_count
#print axioms TwoBranchMinusOneBall.exists_heavy_ball
#print axioms TwoBranchMinusOneBall.ball_average_le_F
#print axioms TwoBranchMinusOneBall.affineWord_counted
