import Collatz.Community.Ledger.CatalanParityWords

/-!
# Catalan parity words: the converse (n-891f4f406b)

Second Lean piece of the paper n-891f4f406b ("Catalan parity words"), after
`CatalanParityWords` (n-e38454f4ff). For the shortcut map `T`, the excess of an orbit after `j`
steps is the number of odd inputs minus the number of even inputs among `x, T x, …, T^(j-1) x`.

* `firstPassage_xw`: for a Dyck word `w` of semilength `m`, the excess of `x_w` first reaches `2`
  at step `2m + 2`.
* `exists_xw_of_firstPassage`: conversely, every odd `x < 4^(m+1)` whose excess first reaches `2`
  at step `2m + 2` equals `x_w` for a Dyck word `w` of semilength `m`.
* `card_firstPassage`: the number of odd `x < 4^(m+1)` whose excess first reaches `2` at step
  `2m + 2` is `catalan m`.

* `firstPassage_iff_records` (criterion (1) of the paper): for odd `x`, the excess first reaches
  `2` at step `2n` exactly when `B_i = 2 i - s_i ≤ 0` for `i < n` and `B_n = 1`, where `s_i`
  (`stime x i`) is the shortcut time of the `i`-th iterate of the accelerated map `Sacc`.
* `mem_list_iff_records`: for odd `x < 4^(m+1)`, `x` is on the list exactly when (1) holds.

This is the finite statement of the paper's first section: "these `Cat_(n-1)` integers are exactly
the odd starts in one period for which the excess of odd over even shortcut inputs first reaches
two at step `2n`", with `n = m + 1`.
-/

namespace CatalanFirstPassage

open ItineraryBijection CatalanParityWords

/-- Parity of the `i`-th shortcut iterate (`true` for odd). -/
def bit (x i : ℕ) : Bool := decide (T^[i] x % 2 = 1)

/-- Excess of odd over even inputs among `x, T x, …, T^(j-1) x`. -/
def excess (x j : ℕ) : ℤ := ∑ i ∈ Finset.range j, if bit x i = true then 1 else -1

/-- The excess first reaches `2` at step `L`. -/
def FirstPassage (L x : ℕ) : Prop := excess x L = 2 ∧ ∀ j < L, excess x j < 2

/-- Shifting the start by one shortcut step shifts the parity index. -/
theorem bit_succ (x i : ℕ) : bit x (i + 1) = bit (T x) i := rfl

/-- The itinerary reads off the parities `bit x i`. -/
theorem itinerary_apply : ∀ (L x : ℕ) (i : Fin L), itinerary L x i = bit x i
  | 0, _, i => i.elim0
  | L + 1, x, i => by
    have e : itinerary (L + 1) x = Fin.cons (decide (x % 2 = 1)) (itinerary L (T x)) := rfl
    rw [e]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      rfl
    · simp only [Fin.cons_succ]
      rw [itinerary_apply L (T x) j]
      rfl

theorem excess_zero (x : ℕ) : excess x 0 = 0 := Finset.sum_range_zero _

theorem excess_succ (x j : ℕ) :
    excess x (j + 1) = excess x j + (if bit x j = true then 1 else -1) :=
  Finset.sum_range_succ _ _

/-- Peeling off the first step: the excess of `x` is the first sign plus the excess of `T x`. -/
theorem excess_succ' (x j : ℕ) :
    excess x (j + 1) = (if bit x 0 = true then 1 else -1) + excess (T x) j := by
  unfold excess
  rw [Finset.sum_range_succ']
  exact add_comm _ _

/-- When the parities of `y` spell a list of Dyck steps (`D` for odd), the excess of `y` over a
prefix is the number of `D`s minus the number of `U`s in that prefix. -/
theorem excess_eq_count (y : ℕ) (l : List DyckStep)
    (hl : ∀ i (h : i < l.length), bit y i = decide (l[i] = DyckStep.D)) :
    ∀ k ≤ l.length, excess y k =
      ((l.take k).count DyckStep.D : ℤ) - (l.take k).count DyckStep.U := by
  intro k
  induction k with
  | zero => intro _; simp [excess]
  | succ k ih =>
    intro hk
    have hk' : k < l.length := by omega
    rw [excess_succ, ih (by omega), hl k hk', List.take_add_one, List.getElem?_eq_getElem hk',
      Option.toList_some, List.count_append, List.count_append]
    rcases DyckStep.dichotomy l[k] with h | h <;> rw [h] <;> simp <;> ring

theorem wordList_eq (w : DyckWord) :
    wordList w = (true :: w.toList.map (fun s => decide (s = DyckStep.D))) ++ [true] := rfl

theorem wordList_getD_zero (w : DyckWord) : (wordList w).getD 0 false = true := by
  rw [wordList_eq]
  simp

theorem wordList_getD_succ (w : DyckWord) (k : ℕ) (hk : k < w.toList.length) :
    (wordList w).getD (k + 1) false = decide (w.toList[k] = DyckStep.D) := by
  rw [wordList_eq, List.getD_eq_getElem _ _ (by simp; omega)]
  simp [hk]

theorem wordList_getD_last (w : DyckWord) :
    (wordList w).getD (w.toList.length + 1) false = true := by
  rw [wordList_eq, List.getD_eq_getElem _ _ (by simp)]
  simp

/-- The first `2m + 2` parities of `x_w` are the letters of `1 w 1`. -/
theorem bit_xw (m : ℕ) (w : DyckWord) (i : ℕ) (hi : i < 2 * m + 2) :
    bit (xw m w) i = (wordList w).getD i false := by
  have h := congrFun (itinerary_xw m w) ⟨i, hi⟩
  rw [itinerary_apply] at h
  exact h

theorem firstPassage_xw (m : ℕ) (w : DyckWord) (hw : w.semilength = m) :
    FirstPassage (2 * m + 2) (xw m w) := by
  have hlen : w.toList.length = 2 * m := by
    rw [← DyckWord.two_mul_semilength_eq_length, hw]
  have h0 : bit (xw m w) 0 = true := by
    rw [bit_xw m w 0 (by omega), wordList_getD_zero]
  have hmid : ∀ i (h : i < w.toList.length),
      bit (T (xw m w)) i = decide (w.toList[i] = DyckStep.D) := by
    intro i h
    rw [← bit_succ, bit_xw m w (i + 1) (by omega), wordList_getD_succ w i h]
  have hlast : bit (xw m w) (2 * m + 1) = true := by
    rw [bit_xw m w (2 * m + 1) (by omega), ← hlen, wordList_getD_last]
  have hex : ∀ k ≤ 2 * m, excess (xw m w) (k + 1) =
      1 + (((w.toList.take k).count DyckStep.D : ℤ) - (w.toList.take k).count DyckStep.U) := by
    intro k hk
    rw [excess_succ', h0, ite_eq_left rfl, excess_eq_count _ _ hmid k (by omega)]
  refine ⟨?_, ?_⟩
  · have h1 := hex (2 * m) le_rfl
    rw [List.take_of_length_le (show w.toList.length ≤ 2 * m by omega),
      w.count_U_eq_count_D] at h1
    rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, excess_succ, h1, hlast, ite_eq_left rfl]
    ring
  · intro j hj
    rcases j with _ | k
    · rw [excess_zero]
      norm_num
    · rw [hex k (by omega)]
      have := w.count_D_le_count_U k
      omega

theorem exists_xw_of_firstPassage (m x : ℕ) (hx : x < 4 ^ (m + 1)) (hodd : x % 2 = 1)
    (hF : FirstPassage (2 * m + 2) x) : ∃ w : DyckWord, w.semilength = m ∧ xw m w = x := by
  obtain ⟨hF2, hFlt⟩ := hF
  obtain ⟨l, hlen, hl⟩ : ∃ l : List DyckStep, l.length = 2 * m ∧
      ∀ i (h : i < l.length), bit (T x) i = decide (l[i] = DyckStep.D) := by
    refine ⟨(List.range (2 * m)).map
      (fun i => if bit (T x) i = true then DyckStep.D else DyckStep.U), by simp, ?_⟩
    intro i h
    simp only [List.getElem_map, List.getElem_range]
    cases bit (T x) i <;> rfl
  have h0 : bit x 0 = true := decide_eq_true hodd
  have hex : ∀ k ≤ 2 * m, excess x (k + 1) =
      1 + (((l.take k).count DyckStep.D : ℤ) - (l.take k).count DyckStep.U) := by
    intro k hk
    rw [excess_succ', h0, ite_eq_left rfl, excess_eq_count _ _ hl k (by omega)]
  have hpre : ∀ k ≤ 2 * m, (l.take k).count DyckStep.D ≤ (l.take k).count DyckStep.U := by
    intro k hk
    have h1 := hFlt (k + 1) (by omega)
    rw [hex k hk] at h1
    omega
  have htake : l.take (2 * m) = l := List.take_of_length_le (show l.length ≤ 2 * m by omega)
  have hD : l.count DyckStep.D ≤ l.count DyckStep.U := by
    have := hpre (2 * m) le_rfl
    rwa [htake] at this
  have hlast := hex (2 * m) le_rfl
  rw [htake] at hlast
  rw [show 2 * m + 2 = 2 * m + 1 + 1 by ring, excess_succ, hlast] at hF2
  have hb : bit x (2 * m + 1) = true := by
    cases hb : bit x (2 * m + 1)
    · rw [hb, ite_eq_right Bool.false_ne_true] at hF2
      exfalso
      omega
    · rfl
  rw [hb, ite_eq_left rfl] at hF2
  have hUD : l.count DyckStep.U = l.count DyckStep.D := by omega
  have hDU : ∀ i, (l.take i).count DyckStep.D ≤ (l.take i).count DyckStep.U := by
    intro i
    rcases le_or_gt i (2 * m) with h | h
    · exact hpre i h
    · rw [List.take_of_length_le (show l.length ≤ i by omega)]
      exact hD
  refine ⟨⟨l, hUD, hDU⟩, ?_, ?_⟩
  · have h2 := DyckWord.two_mul_semilength_eq_length (p := ⟨l, hUD, hDU⟩)
    have h3 : (⟨l, hUD, hDU⟩ : DyckWord).toList.length = 2 * m := hlen
    omega
  · have hit : itinerary (2 * m + 2) x = itinerary (2 * m + 2) (xw m ⟨l, hUD, hDU⟩) := by
      rw [itinerary_xw]
      funext i
      rw [itinerary_apply]
      obtain ⟨i, hi⟩ := i
      show bit x i = (wordList ⟨l, hUD, hDU⟩).getD i false
      rcases i with _ | k
      · rw [wordList_getD_zero, h0]
      · rcases lt_or_ge k (2 * m) with hk | hk
        · rw [wordList_getD_succ ⟨l, hUD, hDU⟩ k (show k < l.length by omega), bit_succ]
          exact hl k (by omega)
        · have hk2 : k = 2 * m := by omega
          subst hk2
          have hl2 : 2 * m = (⟨l, hUD, hDU⟩ : DyckWord).toList.length := hlen.symm
          rw [hb, hl2, wordList_getD_last]
    have hmod := modEq_of_itinerary_eq hit
    have e : (2 : ℕ) ^ (2 * m + 2) = 4 ^ (m + 1) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]
      norm_num
    rw [e] at hmod
    exact (hmod.eq_of_lt_of_lt hx (xw_lt m _)).symm

open Classical in
theorem firstPassage_eq_image (m : ℕ) :
    (Finset.range (4 ^ (m + 1))).filter (fun x => x % 2 = 1 ∧ FirstPassage (2 * m + 2) x) =
      Finset.univ.image (fun w : { w : DyckWord // w.semilength = m } => xw m w.1) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hx, hodd, hF⟩
    obtain ⟨w, hw, rfl⟩ := exists_xw_of_firstPassage m x hx hodd hF
    exact ⟨⟨w, hw⟩, rfl⟩
  · rintro ⟨⟨w, hw⟩, rfl⟩
    exact ⟨xw_lt m w, xw_odd m w, firstPassage_xw m w hw⟩

open Classical in
theorem card_firstPassage (m : ℕ) :
    ((Finset.range (4 ^ (m + 1))).filter
      (fun x => x % 2 = 1 ∧ FirstPassage (2 * m + 2) x)).card = catalan m := by
  rw [firstPassage_eq_image, card_xw]

/-! ## Criterion (1): the records of the odd orbit -/

/-- The exponent of `2` in `3 y + 1`. -/
def ev (y : ℕ) : ℕ := (3 * y + 1).factorization 2

/-- The accelerated map: the odd part of `3 y + 1`. -/
def Sacc (y : ℕ) : ℕ := (3 * y + 1) / 2 ^ ev y

/-- `stime x i`: the shortcut time `s_i` of `Sacc^i x`, i.e. `T^[s_i] x = Sacc^i x` for odd `x`. -/
def stime (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => stime x i + ev (Sacc^[i] x)

theorem pow_ev_dvd (y : ℕ) : 2 ^ ev y ∣ 3 * y + 1 := Nat.ordProj_dvd _ _

theorem pow_dvd_of_le_ev {y j : ℕ} (hj : j ≤ ev y) : 2 ^ j ∣ 3 * y + 1 :=
  (pow_dvd_pow 2 hj).trans (pow_ev_dvd y)

theorem Sacc_odd (y : ℕ) : Sacc y % 2 = 1 := by
  have h := Nat.not_dvd_ordCompl Nat.prime_two (show 3 * y + 1 ≠ 0 by omega)
  unfold Sacc ev
  omega

theorem one_le_ev {y : ℕ} (hy : y % 2 = 1) : 1 ≤ ev y := by
  have h : 2 ^ 1 ∣ 3 * y + 1 := ⟨(3 * y + 1) / 2, by omega⟩
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h

theorem T_iter_odd {y : ℕ} (hy : y % 2 = 1) :
    ∀ j, 1 ≤ j → j ≤ ev y → T^[j] y = (3 * y + 1) / 2 ^ j
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => by
      rw [Function.iterate_one]
      obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
      rw [T_odd, pow_one]
      omega
  | j + 2, _, hj => by
      have ih := T_iter_odd hy (j + 1) (by omega) (by omega)
      rw [Function.iterate_succ_apply', ih]
      obtain ⟨c, hc⟩ := pow_dvd_of_le_ev hj
      have e1 : (3 * y + 1) / 2 ^ (j + 1) = 2 * c := by
        rw [hc, show 2 ^ (j + 2) * c = 2 ^ (j + 1) * (2 * c) by ring,
          Nat.mul_div_cancel_left _ (by positivity)]
      have e2 : (3 * y + 1) / 2 ^ (j + 2) = c := by
        rw [hc, Nat.mul_div_cancel_left _ (by positivity)]
      rw [e1, e2, T_even]

theorem T_iter_ev {y : ℕ} (hy : y % 2 = 1) : T^[ev y] y = Sacc y :=
  T_iter_odd hy _ (one_le_ev hy) le_rfl

theorem T_iter_even_mid {y : ℕ} (hy : y % 2 = 1) {j : ℕ} (h1 : 1 ≤ j) (hj : j < ev y) :
    T^[j] y % 2 = 0 := by
  rw [T_iter_odd hy j h1 hj.le]
  obtain ⟨c, hc⟩ := pow_dvd_of_le_ev (y := y) (j := j + 1) hj
  rw [hc, show 2 ^ (j + 1) * c = 2 ^ j * (2 * c) by ring,
    Nat.mul_div_cancel_left _ (by positivity)]
  omega

theorem Sacc_iter_odd {x : ℕ} (hx : x % 2 = 1) : ∀ i, Sacc^[i] x % 2 = 1
  | 0 => hx
  | i + 1 => by
      rw [Function.iterate_succ_apply']
      exact Sacc_odd _

theorem T_iter_stime {x : ℕ} (hx : x % 2 = 1) : ∀ i, T^[stime x i] x = Sacc^[i] x
  | 0 => rfl
  | i + 1 => by
      show T^[stime x i + ev (Sacc^[i] x)] x = Sacc^[i + 1] x
      rw [add_comm, Function.iterate_add_apply, T_iter_stime hx i,
        T_iter_ev (Sacc_iter_odd hx i), Function.iterate_succ_apply']

theorem bit_stime {x : ℕ} (hx : x % 2 = 1) (i : ℕ) : bit x (stime x i) = true := by
  unfold bit
  rw [T_iter_stime hx]
  simp [Sacc_iter_odd hx i]

theorem bit_mid {x : ℕ} (hx : x % 2 = 1) (i d : ℕ) (hd : 1 + d < ev (Sacc^[i] x)) :
    bit x (stime x i + 1 + d) = false := by
  unfold bit
  rw [show stime x i + 1 + d = (1 + d) + stime x i by ring, Function.iterate_add_apply,
    T_iter_stime hx, T_iter_even_mid (Sacc_iter_odd hx i) (by omega) hd]
  simp

theorem excess_mid {x : ℕ} (hx : x % 2 = 1) (i : ℕ) :
    ∀ d, 1 + d ≤ ev (Sacc^[i] x) →
      excess x (stime x i + 1 + d) = excess x (stime x i) + 1 - d
  | 0, _ => by
      rw [add_zero, excess_succ, bit_stime hx]
      simp
  | d + 1, hd => by
      rw [show stime x i + 1 + (d + 1) = (stime x i + 1 + d) + 1 by ring, excess_succ,
        excess_mid hx i d (by omega), bit_mid hx i d (by omega)]
      simp only [Bool.false_eq_true, ite_false]
      push_cast
      ring

/-- The excess just before the `i`-th odd input is `B_i = 2 i - s_i`. -/
theorem excess_stime {x : ℕ} (hx : x % 2 = 1) :
    ∀ i, excess x (stime x i) = 2 * (i : ℤ) - stime x i
  | 0 => by simp [stime, excess]
  | i + 1 => by
      obtain ⟨e, he⟩ : ∃ e, ev (Sacc^[i] x) = e + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (one_le_ev (Sacc_iter_odd hx i))).symm⟩
      have h := excess_mid hx i e (by omega)
      have hs : stime x (i + 1) = stime x i + 1 + e := by
        show stime x i + ev (Sacc^[i] x) = _
        omega
      rw [hs, h, excess_stime hx i]
      push_cast
      ring

/-- Between two odd inputs the excess decreases by one per step. -/
theorem excess_interval {x : ℕ} (hx : x % 2 = 1) (i t : ℕ) (h1 : stime x i < t)
    (h2 : t ≤ stime x (i + 1)) : excess x t = 2 * ((i : ℤ) + 1) - t := by
  obtain ⟨d, rfl⟩ : ∃ d, t = stime x i + 1 + d := ⟨t - stime x i - 1, by omega⟩
  have hs : stime x (i + 1) = stime x i + ev (Sacc^[i] x) := rfl
  rw [excess_mid hx i d (by omega), excess_stime hx i]
  push_cast
  ring

theorem stime_succ_gt {x : ℕ} (hx : x % 2 = 1) (i : ℕ) : stime x i < stime x (i + 1) := by
  have := one_le_ev (Sacc_iter_odd hx i)
  show stime x i < stime x i + ev (Sacc^[i] x)
  omega

theorem le_stime {x : ℕ} (hx : x % 2 = 1) : ∀ i, i ≤ stime x i
  | 0 => le_rfl
  | i + 1 => by
      have := le_stime hx i
      have := stime_succ_gt hx i
      omega

theorem stime_strictMono {x : ℕ} (hx : x % 2 = 1) : StrictMono (stime x) :=
  strictMono_nat_of_lt_succ (stime_succ_gt hx)

theorem exists_interval {x : ℕ} (hx : x % 2 = 1) {t : ℕ} (ht : 0 < t) :
    ∃ i, stime x i < t ∧ t ≤ stime x (i + 1) := by
  classical
  have hex : ∃ i, t ≤ stime x (i + 1) := ⟨t, le_trans (Nat.le_succ t) (le_stime hx (t + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]
    exact ht
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    omega

/-- **Criterion (1) of n-891f4f406b.** For odd `x`, the excess first reaches `2` at step `2 n`
exactly when the records `B_i = 2 i - s_i` satisfy `B_i ≤ 0` for `i < n` and `B_n = 1`. -/
theorem firstPassage_iff_records {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    FirstPassage (2 * n) x ↔ (∀ i < n, 2 * i ≤ stime x i) ∧ stime x n + 1 = 2 * n := by
  constructor
  · rintro ⟨h2, hlt⟩
    have hn : 0 < 2 * n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp [excess] at h2
      · omega
    obtain ⟨k, hk1, hk2⟩ := exists_interval hx hn
    have hk := excess_interval hx k (2 * n) hk1 hk2
    rw [h2] at hk
    push_cast at hk
    have hkn : k = n := by omega
    subst hkn
    have hsn : stime x k + 1 = 2 * k := by
      by_contra hne
      have hlt' : stime x k + 1 < 2 * k := by omega
      have h3 := hlt _ hlt'
      rw [excess_interval hx k (stime x k + 1) (by omega) (stime_succ_gt hx k)] at h3
      push_cast at h3
      omega
    refine ⟨fun i hi => ?_, hsn⟩
    have hsi : stime x i < stime x k := stime_strictMono hx hi
    have h3 := hlt (stime x i + 1) (by omega)
    rw [excess_interval hx i (stime x i + 1) (by omega) (stime_succ_gt hx i)] at h3
    push_cast at h3
    omega
  · rintro ⟨hrec, hsn⟩
    refine ⟨?_, fun j hj => ?_⟩
    · have := stime_succ_gt hx n
      rw [excess_interval hx n (2 * n) (by omega) (by omega)]
      push_cast
      ring
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        simp [excess]
      · obtain ⟨i, hi1, hi2⟩ := exists_interval hx hpos
        have hin : i < n := by
          by_contra hge
          have := (stime_strictMono hx).monotone (Nat.le_of_not_lt hge)
          omega
        rw [excess_interval hx i j hi1 hi2]
        have := hrec i hin
        omega

/-- **The list in criterion form.** For odd `x < 4^(m+1)`: `x = x_w` for a Dyck word `w` of
semilength `m` exactly when the records of the odd orbit satisfy criterion (1) with `n = m + 1`. -/
theorem mem_list_iff_records (m x : ℕ) (hx : x < 4 ^ (m + 1)) (hodd : x % 2 = 1) :
    (∃ w : DyckWord, w.semilength = m ∧ xw m w = x) ↔
      (∀ i < m + 1, 2 * i ≤ stime x i) ∧ stime x (m + 1) + 1 = 2 * (m + 1) := by
  rw [← firstPassage_iff_records hodd (m + 1), show 2 * (m + 1) = 2 * m + 2 by ring]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact firstPassage_xw m w hw
  · exact exists_xw_of_firstPassage m x hx hodd

end CatalanFirstPassage

#print axioms CatalanFirstPassage.firstPassage_xw
#print axioms CatalanFirstPassage.exists_xw_of_firstPassage
#print axioms CatalanFirstPassage.firstPassage_eq_image
#print axioms CatalanFirstPassage.card_firstPassage
#print axioms CatalanFirstPassage.itinerary_apply
#print axioms CatalanFirstPassage.excess_eq_count
#print axioms CatalanFirstPassage.bit_xw
#print axioms CatalanFirstPassage.excess_stime
#print axioms CatalanFirstPassage.excess_interval
#print axioms CatalanFirstPassage.firstPassage_iff_records
#print axioms CatalanFirstPassage.mem_list_iff_records
