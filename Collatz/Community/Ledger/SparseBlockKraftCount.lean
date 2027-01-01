import Collatz.Community.Ledger.SparseParityWords
import Mathlib.Tactic

/-!
# Cardinal bound for the complementary sparse block

For the complete block `k = k₀ + 2^(4N+100) * j`, `j < 3^N`, with
`2^(4N+100) ∣ 17 + 243 * k₀`, put `B = 10 + 144 * k` and `X = 9 * B - 1`.
At most `81 / (9 * 196609 - 1)` of the block members admit a paying reverse
path `196609 * y < B`, `shortcutStep^[m] y = X` with
`shortcutOddCount m y ≤ N + 4`, in the natural-number form
`bad.card * (9 * 196609 - 1) ≤ 81 * 3^N`.

Proof: assign to each bad member the least suffix length `l` of its path with
`(9 * 196609 - 1) * 2^l < 3^(odd count of the suffix)`.  The reversed parity
words of these suffixes form a prefix-free code.  Members sharing a word have
congruent `X` modulo `3^(odd count)`, and the block step
`1296 * 2^(4N+100)` then bounds each fibre.  Kraft's inequality finishes.
-/

namespace CollatzConjecture.SparseBlockKraftCount

open Function Finset
open SparseBallot (shortcutWord shortcutWord_length shortcutWord_count)

set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

/-- Offset of a forward parity word: `2^l * X = 3^o * r + offset w` when
`w` is the parity word of the `l` shortcut steps from `r` to `X`. -/
def offset : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * offset w
  | true :: w => 3 ^ (w.count true) + 2 * offset w

theorem offset_eq (l x : ℕ) :
    2 ^ l * shortcutStep^[l] x
      = 3 ^ (shortcutOddCount l x) * x + offset (shortcutWord l x) := by
  induction l generalizing x with
  | zero => simp [shortcutWord, offset, shortcutOddCount]
  | succ l ih =>
    have h := ih (shortcutStep x)
    rw [iterate_succ_apply, shortcutWord, shortcutOddCount]
    by_cases he : Even x
    · simp only [if_pos he, add_zero]
      have hstep : shortcutStep x = x / 2 := by simp [shortcutStep, he]
      have hx : x = 2 * (x / 2) := by
        obtain ⟨t, ht⟩ := he; omega
      rw [show (decide (¬Even x) : Bool) = false by simp [he]]
      simp only [offset]
      rw [pow_succ]
      have hxstep : x = 2 * shortcutStep x := by omega
      have hx3 : 3 ^ shortcutOddCount l (shortcutStep x) * x
          = 2 * (3 ^ shortcutOddCount l (shortcutStep x) * shortcutStep x) := by
        rw [← mul_assoc, mul_comm (2 : ℕ) _, mul_assoc, ← hxstep]
      nlinarith [h, hx3]
    · have hstep : 2 * shortcutStep x = 3 * x + 1 := by
        simp only [shortcutStep, if_neg he]
        rw [Nat.even_iff] at he; omega
      rw [show (decide (¬Even x) : Bool) = true by simp [he]]
      simp only [offset, if_neg he]
      have hcount : (shortcutWord l (shortcutStep x)).count true
          = shortcutOddCount l (shortcutStep x) := shortcutWord_count l _
      rw [hcount, pow_succ, pow_succ (3 : ℕ) _]
      have hs3 : 3 ^ shortcutOddCount l (shortcutStep x) * (2 * shortcutStep x)
          = 3 ^ shortcutOddCount l (shortcutStep x) * (3 * x + 1) := by
        rw [hstep]
      nlinarith [h, hs3]

theorem affine_bound (l x : ℕ) :
    2 ^ l * (shortcutStep^[l] x + 1)
      ≤ 3 ^ (shortcutOddCount l x) * (x + 2 ^ (l - shortcutOddCount l x)) := by
  induction l generalizing x with
  | zero => simp [shortcutOddCount]
  | succ l ih =>
    have h := ih (shortcutStep x)
    have hle : shortcutOddCount l (shortcutStep x) ≤ l :=
      shortcutOddCount_le l _
    rw [iterate_succ_apply, shortcutOddCount]
    by_cases he : Even x
    · simp only [if_pos he, add_zero]
      have hstep : shortcutStep x = x / 2 := by simp [shortcutStep, he]
      have hx : x = 2 * (x / 2) := by obtain ⟨t, ht⟩ := he; omega
      have hexp : l + 1 - shortcutOddCount l (shortcutStep x)
          = (l - shortcutOddCount l (shortcutStep x)) + 1 := by omega
      rw [hexp, pow_succ, pow_succ]
      -- multiply ih by 2
      have h2 := Nat.mul_le_mul_left 2 h
      have hxstep : x = 2 * shortcutStep x := by omega
      have hx3 : 3 ^ shortcutOddCount l (shortcutStep x) * x
          = 2 * (3 ^ shortcutOddCount l (shortcutStep x) * shortcutStep x) := by
        rw [← mul_assoc, mul_comm (2 : ℕ) _, mul_assoc, ← hxstep]
      nlinarith [h2, hx3]
    · simp only [if_neg he]
      have hstep : 2 * shortcutStep x = 3 * x + 1 := by
        simp only [shortcutStep, if_neg he]
        rw [Nat.even_iff] at he; omega
      have hexp : l + 1 - (shortcutOddCount l (shortcutStep x) + 1)
          = l - shortcutOddCount l (shortcutStep x) := by omega
      rw [hexp, pow_succ, pow_succ]
      have h2 := Nat.mul_le_mul_left 2 h
      have hs3 : 3 ^ shortcutOddCount l (shortcutStep x) * (2 * shortcutStep x)
          = 3 ^ shortcutOddCount l (shortcutStep x) * (3 * x + 1) := by
        rw [hstep]
      have ha1 : 3 ^ shortcutOddCount l (shortcutStep x)
          ≤ 3 ^ shortcutOddCount l (shortcutStep x)
            * 2 ^ (l - shortcutOddCount l (shortcutStep x)) := by
        nth_rewrite 1 [← mul_one (3 ^ shortcutOddCount l (shortcutStep x))]
        exact Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))
      nlinarith [h2, hs3, ha1]

theorem even_bound (l x : ℕ) (hx : 0 < x) :
    2 ^ (l - shortcutOddCount l x) * shortcutStep^[l] x
      ≤ 2 ^ (shortcutOddCount l x) * x := by
  induction l generalizing x with
  | zero => simp [shortcutOddCount]
  | succ l ih =>
    have hpos : 0 < shortcutStep x := by
      by_cases he : Even x
      · simp only [shortcutStep, if_pos he]
        obtain ⟨t, ht⟩ := he; omega
      · simp only [shortcutStep, if_neg he]
        rw [Nat.even_iff] at he; omega
    have h := ih (shortcutStep x) hpos
    have hle : shortcutOddCount l (shortcutStep x) ≤ l :=
      shortcutOddCount_le l _
    rw [iterate_succ_apply, shortcutOddCount]
    by_cases he : Even x
    · simp only [if_pos he, add_zero]
      have hstep : shortcutStep x = x / 2 := by simp [shortcutStep, he]
      have hx2 : x = 2 * (x / 2) := by obtain ⟨t, ht⟩ := he; omega
      have hexp : l + 1 - shortcutOddCount l (shortcutStep x)
          = (l - shortcutOddCount l (shortcutStep x)) + 1 := by omega
      rw [hexp, pow_succ]
      have hxstep : x = 2 * shortcutStep x := by omega
      have hx3 : 2 ^ shortcutOddCount l (shortcutStep x) * x
          = 2 * (2 ^ shortcutOddCount l (shortcutStep x) * shortcutStep x) := by
        rw [← mul_assoc, mul_comm (2 : ℕ) _, mul_assoc, ← hxstep]
      nlinarith [h, hx3]
    · simp only [if_neg he]
      have hstep : shortcutStep x ≤ 2 * x := by
        simp only [shortcutStep, if_neg he]
        rw [Nat.even_iff] at he; omega
      have hexp : l + 1 - (shortcutOddCount l (shortcutStep x) + 1)
          = l - shortcutOddCount l (shortcutStep x) := by omega
      rw [hexp, pow_succ]
      have hmul := Nat.mul_le_mul_left
        (2 ^ shortcutOddCount l (shortcutStep x)) hstep
      nlinarith [h, hmul]

theorem shortcutWord_drop (t l x : ℕ) :
    (shortcutWord (t + l) x).drop t = shortcutWord l (shortcutStep^[t] x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 + l = (t + l) + 1 by omega, shortcutWord]
    simp only [List.drop_succ_cons]
    rw [ih (shortcutStep x), iterate_succ_apply]

theorem shortcutOddCount_add (a b x : ℕ) :
    shortcutOddCount (a + b) x
      = shortcutOddCount a x + shortcutOddCount b (shortcutStep^[a] x) := by
  induction a generalizing x with
  | zero => simp [shortcutOddCount]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, shortcutOddCount, shortcutOddCount,
      ih (shortcutStep x), iterate_succ_apply]
    omega

/-- The `B`-value of block member `j`. -/
def blockB (N k₀ j : ℕ) : ℕ := 10 + 144 * (k₀ + 2 ^ (4 * N + 100) * j)

/-- The target `X = 9B - 1` of block member `j`. -/
def blockX (N k₀ j : ℕ) : ℕ := 9 * blockB N k₀ j - 1

/-- A bad block member: some paying path with odd count at most `N + 4`. -/
abbrev Bad (N k₀ j : ℕ) : Prop :=
  ∃ y m, 0 < y ∧ 196609 * y < blockB N k₀ j
    ∧ shortcutStep^[m] y = blockX N k₀ j ∧ shortcutOddCount m y ≤ N + 4

theorem blockB_pos (N k₀ j : ℕ) : 0 < blockB N k₀ j := by
  unfold blockB; omega

theorem blockX_add_one (N k₀ j : ℕ) : blockX N k₀ j + 1 = 9 * blockB N k₀ j := by
  unfold blockX
  have h := blockB_pos N k₀ j
  omega

theorem blockX_eq (N k₀ j : ℕ) :
    blockX N k₀ j = 89 + 1296 * (k₀ + 2 ^ (4 * N + 100) * j) := by
  unfold blockX blockB; omega

theorem blockB_lower {N k₀ j : ℕ} (hdiv : 2 ^ (4 * N + 100) ∣ 17 + 243 * k₀) :
    2 ^ (N + 22) ≤ blockB N k₀ j := by
  obtain ⟨t, ht⟩ := hdiv
  have htpos : 0 < t := by
    by_contra h
    push_neg at h
    interval_cases t <;> simp at ht
  have hge : 2 ^ (4 * N + 100) ≤ 17 + 243 * k₀ := by
    rw [ht]
    calc 2 ^ (4 * N + 100) = 2 ^ (4 * N + 100) * 1 := by ring
      _ ≤ 2 ^ (4 * N + 100) * t := Nat.mul_le_mul_left _ htpos
  have hpow : 2 ^ (N + 31) ≤ 2 ^ (4 * N + 100) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk0 : 0 < k₀ := by
    by_contra h
    push_neg at h
    interval_cases k₀
    simp at hge
    have : (2 : ℕ) ^ (4 * N + 100) ≥ 2 ^ 100 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    omega
  have hsplit : (2 : ℕ) ^ (N + 31) = 512 * 2 ^ (N + 22) := by
    rw [show N + 31 = (N + 22) + 9 by omega, pow_add]; norm_num; ring
  unfold blockB
  nlinarith [hge, hpow, hk0, hsplit, Nat.zero_le (2 ^ (4 * N + 100) * j)]

theorem blockB_upper {N k₀ j : ℕ} (hk0 : k₀ < 2 ^ (4 * N + 100)) (hj : j < 3 ^ N) :
    blockB N k₀ j < 2 ^ (6 * N + 110) := by
  set A := 2 ^ (4 * N + 100) with hA
  have hApos : 0 < A := by positivity
  have h3le : 3 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by norm_num) N
  have h4pos : 0 < 4 ^ N := by positivity
  have hk : k₀ + A * j < 2 * (A * 4 ^ N) := by
    have h1 : A * j < A * 4 ^ N := by
      exact Nat.mul_lt_mul_of_pos_left (by omega) hApos
    have h2 : k₀ < A * 4 ^ N := by
      calc k₀ < A := hk0
        _ = A * 1 := by ring
        _ ≤ A * 4 ^ N := Nat.mul_le_mul_left A h4pos
    omega
  have htarget : 2 ^ (6 * N + 110) = 1024 * (A * 4 ^ N) := by
    calc 2 ^ (6 * N + 110) = 2 ^ (10 + (4 * N + 100) + 2 * N) := by
          rw [show 10 + (4 * N + 100) + 2 * N = 6 * N + 110 by omega]
      _ = 2 ^ 10 * 2 ^ (4 * N + 100) * 2 ^ (2 * N) := by
          rw [pow_add, pow_add]
      _ = 1024 * (A * 4 ^ N) := by
          rw [hA, show (4 : ℕ) ^ N = 2 ^ (2 * N) by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
          norm_num
          ring
  rw [htarget]
  unfold blockB
  rw [← hA]
  have hD : 0 < A * 4 ^ N := Nat.mul_pos hApos h4pos
  omega

/-- Profitability of the whole paying path, from the size of `B`. -/
theorem profitable_of_paying {N B y m : ℕ} (hB : 2 ^ (N + 22) ≤ B)
    (hy : 0 < y) (hpay : 196609 * y < B)
    (hpath : shortcutStep^[m] y = 9 * B - 1)
    (hodd : shortcutOddCount m y ≤ N + 4) :
    (9 * 196609 - 1) * 2 ^ m < 3 ^ (shortcutOddCount m y) := by
  set o := shortcutOddCount m y with ho
  set a := 2 ^ (m - o) with ha
  have hBpos : 0 < B := lt_of_lt_of_le (by positivity) hB
  have haffine := affine_bound m y
  rw [hpath] at haffine
  have hX1 : 9 * B - 1 + 1 = 9 * B := by omega
  rw [hX1, ← ho, ← ha] at haffine
  -- haffine : 2^m * (9*B) ≤ 3^o * (y + a)
  have heven := even_bound m y hy
  rw [hpath, ← ho, ← ha] at heven
  -- heven : a * (9*B - 1) ≤ 2^o * y
  have hKa : 196609 * a < 2 ^ (N + 1) := by
    have h1 : 8 * B * a ≤ 2 ^ o * y := by
      have hX : 8 * B ≤ 9 * B - 1 := by omega
      calc 8 * B * a = a * (8 * B) := by ring
        _ ≤ a * (9 * B - 1) := Nat.mul_le_mul_left a hX
        _ ≤ 2 ^ o * y := heven
    have h2 : 196609 * (8 * B * a) < 2 ^ (N + 4) * B := by
      calc 196609 * (8 * B * a) ≤ 196609 * (2 ^ o * y) :=
            Nat.mul_le_mul_left _ h1
        _ = 2 ^ o * (196609 * y) := by ring
        _ < 2 ^ o * B := Nat.mul_lt_mul_of_pos_left hpay (by positivity)
        _ ≤ 2 ^ (N + 4) * B :=
            Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by norm_num) hodd)
    have h3 : (8 * B) * (196609 * a) < (8 * B) * 2 ^ (N + 1) := by
      have hsplit : (2 : ℕ) ^ (N + 4) = 8 * 2 ^ (N + 1) := by
        rw [show N + 4 = (N + 1) + 3 by omega, pow_add]; norm_num; ring
      have hsplitB := congrArg (· * B) hsplit
      nlinarith [h2, hsplitB]
    exact Nat.lt_of_mul_lt_mul_left h3
  have hkey : (9 * 196609 - 1) * (y + a) < 9 * B := by
    have hB2 : (9 * 196609 - 1) * 2 ^ (N + 1) ≤ B := by
      calc (9 * 196609 - 1) * 2 ^ (N + 1) ≤ 2 ^ 21 * 2 ^ (N + 1) := by
            apply Nat.mul_le_mul_right; norm_num
        _ = 2 ^ (N + 22) := by rw [← pow_add]; congr 1; omega
        _ ≤ B := hB
    have hmul : 196609 * ((9 * 196609 - 1) * (y + a)) < 196609 * (9 * B) := by
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpos : 0 < y + a := by positivity
  have hlt : ((9 * 196609 - 1) * 2 ^ m) * (y + a) < 3 ^ o * (y + a) := by
    calc ((9 * 196609 - 1) * 2 ^ m) * (y + a)
        = ((9 * 196609 - 1) * (y + a)) * 2 ^ m := by ring
      _ < (9 * B) * 2 ^ m := Nat.mul_lt_mul_of_pos_right hkey (by positivity)
      _ = 2 ^ m * (9 * B) := by ring
      _ ≤ 3 ^ o * (y + a) := haffine
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Scaled Kraft inequality for a prefix-free set of binary words. -/
theorem kraft_scaled (S : Finset (List Bool)) (L : ℕ)
    (hlen : ∀ w ∈ S, w.length ≤ L)
    (hpf : ∀ w ∈ S, ∀ v ∈ S, w ≠ v → ¬ (w <+: v)) :
    ∑ w ∈ S, 2 ^ (L - w.length) ≤ 2 ^ L := by
  classical
  -- extensions of w to length L
  set ext : List Bool → Finset (List Bool) :=
    fun w => (SparseBallot.words (L - w.length)).image (fun u => w ++ u) with hext
  have hcard : ∀ w ∈ S, (ext w).card = 2 ^ (L - w.length) := by
    intro w _
    show ((SparseBallot.words (L - w.length)).image (fun u => w ++ u)).card = _
    rw [Finset.card_image_of_injective]
    · exact SparseBallot.card_words _
    · intro a b h
      exact List.append_cancel_left h
  have hsub : S.biUnion ext ⊆ SparseBallot.words L := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨w, hw, hv⟩ := hv
    change v ∈ (SparseBallot.words (L - w.length)).image (fun u => w ++ u) at hv
    rw [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [SparseBallot.mem_words] at hu ⊢
    rw [List.length_append, hu]
    have := hlen w hw
    omega
  have hdisj : (S : Set (List Bool)).Pairwise (Disjoint on ext) := by
    intro w hw v hv hwv
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxw hxv
    change x ∈ (SparseBallot.words (L - w.length)).image (fun u => w ++ u) at hxw
    change x ∈ (SparseBallot.words (L - v.length)).image (fun u => v ++ u) at hxv
    rw [Finset.mem_image] at hxw hxv
    obtain ⟨a, _, rfl⟩ := hxw
    obtain ⟨b, _, hb⟩ := hxv
    -- w ++ a = v ++ b, so shorter of w, v is a prefix of the other
    by_cases hle : w.length ≤ v.length
    · apply hpf w hw v hv hwv
      refine ⟨v.drop w.length, ?_⟩
      have htake : (w ++ a).take w.length = w := List.take_left
      have htake2 : (v ++ b).take w.length = v.take w.length := by
        rw [List.take_append_of_le_length hle]
      have : w = v.take w.length := by
        calc w = (w ++ a).take w.length := htake.symm
          _ = (v ++ b).take w.length := by rw [hb]
          _ = v.take w.length := htake2
      nth_rewrite 1 [this]
      exact List.take_append_drop _ _
    · push_neg at hle
      apply hpf v hv w hw (Ne.symm hwv)
      refine ⟨w.drop v.length, ?_⟩
      have htake : (v ++ b).take v.length = v := List.take_left
      have htake2 : (w ++ a).take v.length = w.take v.length := by
        rw [List.take_append_of_le_length hle.le]
      have : v = w.take v.length := by
        calc v = (v ++ b).take v.length := htake.symm
          _ = (w ++ a).take v.length := by rw [← hb]
          _ = w.take v.length := htake2
      nth_rewrite 1 [this]
      exact List.take_append_drop _ _
  calc ∑ w ∈ S, 2 ^ (L - w.length)
      = ∑ w ∈ S, (ext w).card := Finset.sum_congr rfl fun w hw => (hcard w hw).symm
    _ = (S.biUnion ext).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (SparseBallot.words L).card := Finset.card_le_card hsub
    _ = 2 ^ L := SparseBallot.card_words L

/-- Data assigned to a bad member: its least profitable suffix word. -/
abbrev Assigned (N k₀ j : ℕ) (w : List Bool) : Prop :=
  ∃ l r y m, w = (shortcutWord l r).reverse ∧ l ≤ m
    ∧ shortcutStep^[l] r = blockX N k₀ j
    ∧ shortcutStep^[m] y = blockX N k₀ j
    ∧ r = shortcutStep^[m - l] y
    ∧ (9 * 196609 - 1) * 2 ^ l < 3 ^ (shortcutOddCount l r)
    ∧ shortcutOddCount l r ≤ N + 4
    ∧ ∀ l' < l, ¬ ((9 * 196609 - 1) * 2 ^ l'
        < 3 ^ (shortcutOddCount l' (shortcutStep^[m - l'] y)))

theorem exists_assigned {N k₀ j : ℕ} (hdiv : 2 ^ (4 * N + 100) ∣ 17 + 243 * k₀)
    (hbad : Bad N k₀ j) : ∃ w, Assigned N k₀ j w := by
  obtain ⟨y, m, hy, hpay, hpath, hodd⟩ := hbad
  have hB := blockB_lower (N := N) (k₀ := k₀) (j := j) hdiv
  have hprof_m : (9 * 196609 - 1) * 2 ^ m < 3 ^ (shortcutOddCount m y) := by
    apply profitable_of_paying hB hy hpay _ hodd
    exact hpath
  -- least profitable suffix length
  set P : ℕ → Prop := fun l => l ≤ m ∧ (9 * 196609 - 1) * 2 ^ l
    < 3 ^ (shortcutOddCount l (shortcutStep^[m - l] y)) with hP
  have hex : ∃ l, P l := by
    refine ⟨m, le_refl m, ?_⟩
    simp only [Nat.sub_self, iterate_zero, id]
    exact hprof_m
  set l := Nat.find hex with hl
  have hspec := Nat.find_spec hex
  simp only [hP] at hspec
  obtain ⟨hlm, hlprof⟩ := hspec
  have hmin : ∀ l' < l, ¬ P l' := fun l' hl' => Nat.find_min hex hl'
  refine ⟨(shortcutWord l (shortcutStep^[m - l] y)).reverse,
    l, shortcutStep^[m - l] y, y, m, rfl, hlm, ?_, hpath, rfl, hlprof, ?_, ?_⟩
  · have : shortcutStep^[l] (shortcutStep^[m - l] y) = shortcutStep^[m] y := by
      rw [← iterate_add_apply]
      congr 1
      omega
    rw [this, hpath]
  · have hadd := shortcutOddCount_add (m - l) l y
    rw [show m - l + l = m by omega] at hadd
    omega
  · intro l' hl' hprof'
    apply hmin l' hl'
    exact ⟨by omega, hprof'⟩

theorem fiber_card_mul_le {N k₀ o j₀ : ℕ} (ho : o ≤ N + 4)
    {F : Finset ℕ} (hF : F ⊆ Finset.range (3 ^ N))
    (hcong : ∀ j ∈ F, blockX N k₀ j ≡ blockX N k₀ j₀ [MOD 3 ^ o]) :
    F.card * 3 ^ o ≤ 81 * 3 ^ N := by
  by_cases ho4 : o ≤ 4
  · have hcard : F.card ≤ 3 ^ N := by
      calc F.card ≤ (Finset.range (3 ^ N)).card := Finset.card_le_card hF
        _ = 3 ^ N := Finset.card_range _
    calc F.card * 3 ^ o ≤ 3 ^ N * 3 ^ 4 :=
          Nat.mul_le_mul hcard (Nat.pow_le_pow_right (by norm_num) ho4)
      _ = 81 * 3 ^ N := by ring
  · push_neg at ho4
    set e := o - 4 with he
    have heo : o = e + 4 := by omega
    have heN : e ≤ N := by omega
    -- all j in F are congruent to j₀ modulo 3^e
    have hmod : ∀ j ∈ F, j ≡ j₀ [MOD 3 ^ e] := by
      intro j hj
      have h := hcong j hj
      rw [blockX_eq, blockX_eq, heo] at h
      -- cancel common 89 + 1296*k₀ part: X_j = C + 1296*2^L*j
      have hform : ∀ t : ℕ, 89 + 1296 * (k₀ + 2 ^ (4 * N + 100) * t)
          = (89 + 1296 * k₀) + 81 * (16 * 2 ^ (4 * N + 100) * t) := by
        intro t; ring
      rw [hform j, hform j₀] at h
      have h2 : 81 * (16 * 2 ^ (4 * N + 100) * j)
          ≡ 81 * (16 * 2 ^ (4 * N + 100) * j₀) [MOD 3 ^ (e + 4)] :=
        Nat.ModEq.add_left_cancel' _ h
      have h3 : 16 * 2 ^ (4 * N + 100) * j
          ≡ 16 * 2 ^ (4 * N + 100) * j₀ [MOD 3 ^ e] := by
        have h81 : (81 : ℕ) = 3 ^ 4 := by norm_num
        rw [h81, show e + 4 = 4 + e by omega, pow_add] at h2
        have h2' : (3 ^ 4 * (16 * 2 ^ (4 * N + 100) * j)) % (3 ^ 4 * 3 ^ e)
            = (3 ^ 4 * (16 * 2 ^ (4 * N + 100) * j₀)) % (3 ^ 4 * 3 ^ e) := h2
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2'
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h2'
      have hcop : Nat.Coprime (3 ^ e) (16 * 2 ^ (4 * N + 100)) := by
        apply Nat.Coprime.mul_right
        · exact Nat.Coprime.pow_left e (by norm_num [Nat.Coprime])
        · exact Nat.Coprime.pow _ _ (by norm_num [Nat.Coprime])
      exact Nat.ModEq.cancel_left_of_coprime hcop h3
    -- inject F into range (3^(N-e)) via j ↦ j / 3^e
    have hcard : F.card ≤ 3 ^ (N - e) := by
      have hinj : Set.InjOn (fun j => j / 3 ^ e) F := by
        intro a ha b hb hab
        have hmodab : a ≡ b [MOD 3 ^ e] := (hmod a ha).trans (hmod b hb).symm
        have hmodab' : a % (3 ^ e) = b % (3 ^ e) := hmodab
        have ea := Nat.div_add_mod a (3 ^ e)
        have eb := Nat.div_add_mod b (3 ^ e)
        dsimp only at hab
        rw [hab] at ea
        omega
      calc F.card ≤ (Finset.range (3 ^ (N - e))).card := by
            apply Finset.card_le_card_of_injOn (fun j => j / 3 ^ e) _ hinj
            intro j hj
            dsimp only
            rw [Finset.mem_coe, Finset.mem_range]
            have hjN : j < 3 ^ N := Finset.mem_range.mp (hF hj)
            rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 3 ^ e)]
            calc j < 3 ^ N := hjN
              _ = 3 ^ (N - e) * 3 ^ e := by
                    rw [← pow_add]; congr 1; omega
        _ = 3 ^ (N - e) := Finset.card_range _
    calc F.card * 3 ^ o = F.card * (81 * 3 ^ e) := by
          rw [heo, pow_add]; ring
      _ = 81 * (F.card * 3 ^ e) := by ring
      _ ≤ 81 * (3 ^ (N - e) * 3 ^ e) :=
          Nat.mul_le_mul_left 81 (Nat.mul_le_mul_right _ hcard)
      _ = 81 * 3 ^ N := by
          rw [← pow_add]; congr 2; omega

/-- **Cardinal bound.** At most `81 / (9 * 196609 - 1)` of the complete
`3^N` block is bad, in natural-number form. -/
theorem bad_card_mul_le {N k₀ : ℕ} (hk0 : k₀ < 2 ^ (4 * N + 100))
    (hdiv : 2 ^ (4 * N + 100) ∣ 17 + 243 * k₀) :
    ((Finset.range (3 ^ N)).filter (Bad N k₀)).card * (9 * 196609 - 1)
      ≤ 81 * 3 ^ N := by
  classical
  set bad := (Finset.range (3 ^ N)).filter (Bad N k₀) with hbad_def
  -- choose an assigned word for every bad member (junk elsewhere)
  have hex : ∀ j, ∃ w, Bad N k₀ j → Assigned N k₀ j w := by
    intro j
    by_cases hj : Bad N k₀ j
    · obtain ⟨w, hw⟩ := exists_assigned hdiv hj
      exact ⟨w, fun _ => hw⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose f hf using hex
  set S := bad.image f with hS
  set L := S.sup List.length with hL
  have hbadj : ∀ j ∈ bad, Bad N k₀ j ∧ j < 3 ^ N := by
    intro j hj
    rw [hbad_def, Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨hj.2, hj.1⟩
  -- properties of words in S
  have hword : ∀ w ∈ S, ∃ j ∈ bad, f j = w ∧ Assigned N k₀ j w := by
    intro w hw
    rw [hS, Finset.mem_image] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    exact ⟨j, hj, rfl, hf j (hbadj j hj).1⟩
  have hlen : ∀ w ∈ S, w.length ≤ L := fun w hw => Finset.le_sup hw
  have hpf : ∀ w ∈ S, ∀ v ∈ S, w ≠ v → ¬ (w <+: v) := by
    intro w hw v hv hwv hpre
    obtain ⟨j₁, hj₁, rfl, l₁, r₁, y₁, m₁, hw₁, hl₁m, hpath₁, _, hr₁, hprof₁, _, _⟩ :=
      hword w hw
    obtain ⟨j₂, hj₂, rfl, l₂, r₂, y₂, m₂, hw₂, hl₂m, hpath₂, _, hr₂, hprof₂, _, hmin₂⟩ :=
      hword v hv
    -- lengths
    have hlen₁ : (f j₁).length = l₁ := by
      rw [hw₁, List.length_reverse, shortcutWord_length]
    have hlen₂ : (f j₂).length = l₂ := by
      rw [hw₂, List.length_reverse, shortcutWord_length]
    have hlt : l₁ < l₂ := by
      obtain ⟨s, hs⟩ := hpre
      have hlen_eq : l₂ = l₁ + s.length := by
        have := congrArg List.length hs
        rw [List.length_append, hlen₁, hlen₂] at this
        omega
      by_cases hs0 : s = []
      · exfalso
        apply hwv
        rw [hs0, List.append_nil] at hs
        exact hs
      · have : 0 < s.length := List.length_pos_of_ne_nil hs0
        omega
    -- forward word of j₁ is the suffix of forward word of j₂
    obtain ⟨s, hs⟩ := hpre
    have hslen : s.length = l₂ - l₁ := by
      have := congrArg List.length hs
      rw [List.length_append, hlen₁, hlen₂] at this
      omega
    have hrev : shortcutWord l₂ r₂ = s.reverse ++ shortcutWord l₁ r₁ := by
      have h := congrArg List.reverse hs
      rw [hw₁, hw₂, List.reverse_append, List.reverse_reverse,
        List.reverse_reverse] at h
      exact h.symm
    have hdrop : (shortcutWord l₂ r₂).drop (l₂ - l₁) = shortcutWord l₁ r₁ := by
      rw [hrev, ← hslen, ← List.length_reverse, List.drop_left]
    have hdrop2 := shortcutWord_drop (l₂ - l₁) l₁ r₂
    rw [show l₂ - l₁ + l₁ = l₂ by omega, hdrop] at hdrop2
    -- hdrop2 : shortcutWord l₁ r₁ = shortcutWord l₁ (step^[l₂-l₁] r₂)
    have hcount : shortcutOddCount l₁ (shortcutStep^[l₂ - l₁] r₂)
        = shortcutOddCount l₁ r₁ := by
      have h1 := shortcutWord_count l₁ r₁
      have h2 := shortcutWord_count l₁ (shortcutStep^[l₂ - l₁] r₂)
      rw [← hdrop2] at h2
      omega
    -- the suffix of path j₂ of length l₁ starts at step^[l₂-l₁] r₂
    have hstart : shortcutStep^[m₂ - l₁] y₂ = shortcutStep^[l₂ - l₁] r₂ := by
      rw [hr₂, ← iterate_add_apply]
      congr 1
      omega
    apply hmin₂ l₁ hlt
    rw [hstart, hcount]
    exact hprof₁
  have hkraft := kraft_scaled S L hlen hpf
  -- fibre bound and profitability for each word
  have hfiber : ∀ w ∈ S, (bad.filter (fun j => f j = w)).card
      * 3 ^ (w.count true) ≤ 81 * 3 ^ N := by
    intro w hw
    obtain ⟨j₀, hj₀, rfl, l₀, r₀, y₀, m₀, hw₀, _, hpath₀, _, _, _, hodd₀, _⟩ :=
      hword w hw
    have hcount₀ : (f j₀).count true = shortcutOddCount l₀ r₀ := by
      rw [hw₀, List.count_reverse, shortcutWord_count]
    rw [hcount₀]
    apply fiber_card_mul_le (k₀ := k₀) (j₀ := j₀) hodd₀
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact Finset.mem_range.mpr (hbadj j hj.1).2
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hjbad, hjf⟩ := hj
      obtain ⟨l, r, y, m, hwj, _, hpathj, _, _, _, hoddj, _⟩ :=
        hf j (hbadj j hjbad).1
      have hlenj : l = l₀ := by
        have e1 : (f j).length = l := by
          rw [hwj, List.length_reverse, shortcutWord_length]
        have e2 : (f j₀).length = l₀ := by
          rw [hw₀, List.length_reverse, shortcutWord_length]
        rw [hjf] at e1
        omega
      have hword_eq : shortcutWord l r = shortcutWord l₀ r₀ := by
        have h : (shortcutWord l r).reverse = (shortcutWord l₀ r₀).reverse := by
          rw [← hwj, ← hw₀, hjf]
        exact List.reverse_injective h
      have hcount_eq : shortcutOddCount l r = shortcutOddCount l₀ r₀ := by
        have e1 := shortcutWord_count l r
        have e2 := shortcutWord_count l₀ r₀
        rw [hword_eq] at e1
        omega
      have hoffj := offset_eq l r
      have hoff₀ := offset_eq l₀ r₀
      rw [hpathj, hcount_eq, hword_eq, hlenj] at hoffj
      rw [hpath₀] at hoff₀
      -- 2^l₀ * X_j = 3^o * r + offset = 2^l₀ * X_j₀  (mod 3^o)
      have hcong : 2 ^ l₀ * blockX N k₀ j
          ≡ 2 ^ l₀ * blockX N k₀ j₀ [MOD 3 ^ shortcutOddCount l₀ r₀] := by
        have e1 : 2 ^ l₀ * blockX N k₀ j
            ≡ offset (shortcutWord l₀ r₀) [MOD 3 ^ shortcutOddCount l₀ r₀] := by
          rw [hoffj, show 3 ^ shortcutOddCount l₀ r₀ * r
              + offset (shortcutWord l₀ r₀)
              = offset (shortcutWord l₀ r₀)
                + 3 ^ shortcutOddCount l₀ r₀ * r by ring]
          exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr ⟨r, by omega⟩ |>.symm
        have e2 : 2 ^ l₀ * blockX N k₀ j₀
            ≡ offset (shortcutWord l₀ r₀) [MOD 3 ^ shortcutOddCount l₀ r₀] := by
          rw [hoff₀, show 3 ^ shortcutOddCount l₀ r₀ * r₀
              + offset (shortcutWord l₀ r₀)
              = offset (shortcutWord l₀ r₀)
                + 3 ^ shortcutOddCount l₀ r₀ * r₀ by ring]
          exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr ⟨r₀, by omega⟩ |>.symm
        exact e1.trans e2.symm
      have hcop : Nat.Coprime (3 ^ shortcutOddCount l₀ r₀) (2 ^ l₀) :=
        Nat.Coprime.pow _ _ (by norm_num [Nat.Coprime])
      exact Nat.ModEq.cancel_left_of_coprime hcop hcong
  have hprof : ∀ w ∈ S, (9 * 196609 - 1) * 2 ^ w.length
      < 3 ^ (w.count true) := by
    intro w hw
    obtain ⟨j, hj, rfl, l, r, y, m, hwj, _, _, _, _, hprofj, _, _⟩ := hword w hw
    have e1 : (f j).length = l := by
      rw [hwj, List.length_reverse, shortcutWord_length]
    have e2 : (f j).count true = shortcutOddCount l r := by
      rw [hwj, List.count_reverse, shortcutWord_count]
    rw [e1, e2]
    exact hprofj
  -- combine
  have hterm : ∀ w ∈ S, (bad.filter (fun j => f j = w)).card
      * (9 * 196609 - 1) * 2 ^ L ≤ 81 * 3 ^ N * 2 ^ (L - w.length) := by
    intro w hw
    set F := (bad.filter (fun j => f j = w)).card with hF
    have hFpos : 0 < F := by
      obtain ⟨j, hj, hjf, _⟩ := hword w hw
      rw [hF, Finset.card_pos]
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjf⟩⟩
    have h1 : F * ((9 * 196609 - 1) * 2 ^ w.length) < 81 * 3 ^ N := by
      calc F * ((9 * 196609 - 1) * 2 ^ w.length)
          < F * 3 ^ (w.count true) :=
            Nat.mul_lt_mul_of_pos_left (hprof w hw) hFpos
        _ ≤ 81 * 3 ^ N := by have := hfiber w hw; rwa [← hF] at this
    have h2 : (F * ((9 * 196609 - 1) * 2 ^ w.length)) * 2 ^ (L - w.length)
        ≤ (81 * 3 ^ N) * 2 ^ (L - w.length) :=
      Nat.mul_le_mul_right _ h1.le
    have hpow : 2 ^ w.length * 2 ^ (L - w.length) = 2 ^ L := by
      rw [← pow_add]
      congr 1
      have := hlen w hw
      omega
    have heq : F * (9 * 196609 - 1) * 2 ^ L
        = (F * ((9 * 196609 - 1) * 2 ^ w.length)) * 2 ^ (L - w.length) := by
      rw [← hpow]; ring
    rw [heq]
    exact h2
  have hsum : bad.card * (9 * 196609 - 1) * 2 ^ L
      ≤ 81 * 3 ^ N * 2 ^ L := by
    have hcard_eq : bad.card
        = ∑ w ∈ S, (bad.filter (fun j => f j = w)).card := by
      rw [hS]
      exact Finset.card_eq_sum_card_fiberwise (fun j hj => Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    calc bad.card * (9 * 196609 - 1) * 2 ^ L
        = ∑ w ∈ S, (bad.filter (fun j => f j = w)).card
            * (9 * 196609 - 1) * 2 ^ L := by
          rw [hcard_eq, Finset.sum_mul, Finset.sum_mul]
      _ ≤ ∑ w ∈ S, 81 * 3 ^ N * 2 ^ (L - w.length) :=
          Finset.sum_le_sum hterm
      _ = 81 * 3 ^ N * ∑ w ∈ S, 2 ^ (L - w.length) := by
          rw [Finset.mul_sum]
      _ ≤ 81 * 3 ^ N * 2 ^ L :=
          Nat.mul_le_mul_left _ hkraft
  exact Nat.le_of_mul_le_mul_right hsum (by positivity)

/-- **Density consequence.** At least `(1 - 1/20000) * 3^N` block members
(in natural-number form) satisfy the log₂ bound for every paying path. -/
theorem good_density_and_log {N k₀ : ℕ} (hk0 : k₀ < 2 ^ (4 * N + 100))
    (hdiv : 2 ^ (4 * N + 100) ∣ 17 + 243 * k₀) :
    19999 * 3 ^ N
      ≤ 20000 * ((Finset.range (3 ^ N)).filter (fun j => ¬ Bad N k₀ j)).card
    ∧ ∀ j < 3 ^ N, ¬ Bad N k₀ j → ∀ y m, 196609 * y < blockB N k₀ j
        → shortcutStep^[m] y = blockX N k₀ j
        → (blockB N k₀ j).log2 < 6 * shortcutOddCount m y + 86 := by
  classical
  have hbad := bad_card_mul_le hk0 hdiv
  constructor
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.range (3 ^ N)) (p := Bad N k₀)
    rw [Finset.card_range] at hsplit
    have h20000 : 20000 * ((Finset.range (3 ^ N)).filter (Bad N k₀)).card
        ≤ 3 ^ N := by
      have hpos : 0 < 3 ^ N := by positivity
      omega
    omega
  · intro j hj hgood y m hpay hpath
    have hodd : N + 5 ≤ shortcutOddCount m y := by
      by_contra h
      push_neg at h
      apply hgood
      refine ⟨y, m, ?_, hpay, hpath, by omega⟩
      by_contra hy
      push_neg at hy
      interval_cases y
      have hzero : ∀ t : ℕ, shortcutStep^[t] 0 = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih => rw [iterate_succ_apply', ih]; rfl
      rw [hzero] at hpath
      unfold blockX at hpath
      have := blockB_pos N k₀ j
      omega
    have hBlt := blockB_upper hk0 hj
    have hlog : (blockB N k₀ j).log2 < 6 * N + 110 := by
      rw [Nat.log2_lt (blockB_pos N k₀ j).ne']
      exact hBlt
    omega

#print axioms bad_card_mul_le
#print axioms good_density_and_log

end CollatzConjecture.SparseBlockKraftCount
