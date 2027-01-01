import Mathlib

/-!
# Exact counts of first-`m` parity words (Terras–Everett)

For the shortcut map `T n = n/2` (even), `(3n+1)/2` (odd), the first `m` parities
of `n` depend only on `n mod 2^m`, and every word of length `m` occurs exactly once
among `0, …, 2^m - 1`.  Consequences proved here:

* `card_filter_range_mul`: for any property `P` of words, the number of `n < 2^m * N`
  whose parity word satisfies `P` is exactly `N * #{w | P w}`.
* `card_odd_count`: exactly `N * choose m j` integers `n < 2^m * N` make exactly `j`
  odd steps among their first `m` shortcut steps (Terras's binomial law, exact).

These turn any count over parity words (stopping-time tails, odd-step biases)
into an exact count over integers in full periods.
-/

namespace CollatzConjecture.ParityWordCount

open Finset

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- First `m` parities of the shortcut orbit of `n`. -/
def word (m n : ℕ) : Fin m → Bool := fun i => decide (T^[i.val] n % 2 = 1)

/-- Affine form of the iterates: `T^[i] (r + 2^m t) = T^[i] r + 3^(odd count) 2^(m-i) t`
for `i ≤ m`; we only need the parity statement. -/
theorem iter_add (m t : ℕ) : ∀ i r, i ≤ m →
    ∃ c, T^[i] (r + 2 ^ m * t) = T^[i] r + 2 ^ (m - i) * c := by
  intro i
  induction i with
  | zero => intro r _; exact ⟨t, by simp⟩
  | succ i ih =>
    intro r hi
    obtain ⟨c, hc⟩ := ih r (by omega)
    have hpos : m - i = (m - (i + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc, hpos, pow_succ]
    set a := T^[i] r
    set q := 2 ^ (m - (i + 1))
    rw [show q * 2 * c = 2 * (q * c) by ring]
    unfold T
    by_cases ha : a % 2 = 0
    · refine ⟨c, ?_⟩
      generalize q * c = z
      rw [if_pos (by omega), if_pos ha]; omega
    · refine ⟨3 * c, ?_⟩
      rw [show q * (3 * c) = 3 * (q * c) by ring]
      generalize q * c = z
      rw [if_neg (by omega), if_neg ha]; omega

theorem word_add (m r t : ℕ) : word m (r + 2 ^ m * t) = word m r := by
  funext i
  obtain ⟨c, hc⟩ := iter_add m t i.val r (le_of_lt i.isLt)
  have h2 : 2 ∣ 2 ^ (m - i.val) := dvd_pow_self 2 (by omega)
  simp only [word, hc]
  congr 1
  apply propext
  obtain ⟨e, he⟩ := h2
  rw [he, mul_assoc]; generalize e * c = z; omega

theorem word_mod (m n : ℕ) : word m (n % 2 ^ m) = word m n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ m)]
  rw [word_add]

/-- Injectivity on one period. -/
theorem word_inj (m : ℕ) : ∀ a b, a < 2 ^ m → b < 2 ^ m → word m a = word m b → a = b := by
  induction m with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ m ih =>
    intro a b ha hb h
    -- first parity agrees
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [word, Function.iterate_zero, id] at h0
    have hpar : a % 2 = b % 2 := by
      by_cases x : a % 2 = 1 <;> by_cases y : b % 2 = 1 <;> simp_all <;> omega
    -- tails: word m (T a) = word m (T b)
    have htail : word m (T a) = word m (T b) := by
      funext i
      have := congrFun h ⟨i.val + 1, by omega⟩
      simp only [word, Function.iterate_succ_apply] at this ⊢; exact this
    -- reduce mod 2^m
    have hm := ih (T a % 2 ^ m) (T b % 2 ^ m) (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) (by rw [word_mod, word_mod, htail])
    -- T a ≡ T b mod 2^m with same parity determines a ≡ b mod 2^(m+1)
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    unfold T at hm
    by_cases ha2 : a % 2 = 0
    · rw [if_pos ha2, if_pos (by omega)] at hm
      have := Nat.ModEq.mul_left' 2 (show a / 2 ≡ b / 2 [MOD 2 ^ m] from hm)
      rw [← hp] at this
      unfold Nat.ModEq at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rw [if_neg ha2, if_neg (by omega)] at hm
      have h1 := Nat.ModEq.mul_left' 2 (show (3 * a + 1) / 2 ≡ (3 * b + 1) / 2 [MOD 2 ^ m] from hm)
      rw [← hp] at h1
      have h3 : 3 * a + 1 ≡ 3 * b + 1 [MOD 2 ^ (m + 1)] := by
        have e1 : 2 * ((3 * a + 1) / 2) = 3 * a + 1 := by omega
        have e2 : 2 * ((3 * b + 1) / 2) = 3 * b + 1 := by omega
        rwa [e1, e2] at h1
      have h4 := Nat.ModEq.add_right_cancel' 1 h3
      have hc : Nat.gcd (2 ^ (m + 1)) 3 = 1 :=
        Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 2 3)
      have h5 := Nat.ModEq.cancel_left_of_coprime hc h4
      unfold Nat.ModEq at h5
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h5

/-- The parity word map is a bijection from one period onto all words. -/
theorem word_bij (m : ℕ) :
    Function.Bijective (fun x : Fin (2 ^ m) => word m x.val) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun x y h => Fin.ext (word_inj m x.val y.val x.isLt y.isLt h), by simp⟩

theorem card_filter_range (m : ℕ) (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    ((range (2 ^ m)).filter (fun n => P (word m n))).card = (univ.filter P).card := by
  refine Finset.card_bij (fun n _ => word m n) ?_ ?_ ?_
  · intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨mem_univ _, hn.2⟩
  · intro x hx y hy h
    simp only [mem_filter, mem_range] at hx hy
    exact word_inj m x y hx.1 hy.1 h
  · intro w hw
    obtain ⟨x, hx⟩ := (word_bij m).2 w
    simp only [mem_filter] at hw
    refine ⟨x.val, ?_, hx⟩
    simp only [mem_filter, mem_range]
    exact ⟨x.isLt, by rw [show word m x.val = w from hx]; exact hw.2⟩

theorem card_filter_range_mul (m N : ℕ) (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    ((range (2 ^ m * N)).filter (fun n => P (word m n))).card = N * (univ.filter P).card := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 ^ m * (N + 1) = 2 ^ m * N + 2 ^ m by ring, range_add, filter_union,
      card_union_of_disjoint (disjoint_filter_filter (disjoint_range_addLeftEmbedding _ _)),
      ih, filter_map, card_map, add_mul, one_mul]
    congr 1
    rw [← card_filter_range m P]
    congr 1
    ext n
    simp only [mem_filter, mem_range, Function.comp, addLeftEmbedding_apply]
    rw [add_comm (2 ^ m * N) n, word_add]

/-- Terras's binomial law, exact on full periods: exactly `N * choose m j` integers
`n < 2^m N` make exactly `j` odd steps among their first `m` shortcut steps. -/
theorem card_odd_count (m N j : ℕ) :
    ((range (2 ^ m * N)).filter
      (fun n => (univ.filter (fun i : Fin m => word m n i = true)).card = j)).card
      = N * m.choose j := by
  rw [card_filter_range_mul m N (fun w => (univ.filter (fun i => w i = true)).card = j)]
  congr 1
  -- words with j trues ↔ j-subsets of Fin m
  have : (univ.filter (fun w : Fin m → Bool => (univ.filter (fun i => w i = true)).card = j))
      = (powersetCard j (univ : Finset (Fin m))).map
          ⟨fun s i => decide (i ∈ s), fun s t h => by
            ext i; have := congrFun h i; simpa using this⟩ := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_powersetCard, subset_univ]
    constructor
    · intro hw
      refine ⟨univ.filter (fun i => w i = true), hw, ?_⟩
      funext i
      show decide (i ∈ univ.filter (fun i => w i = true)) = w i
      simp
    · rintro ⟨s, hs, rfl⟩
      show (univ.filter (fun i => decide (i ∈ s) = true)).card = j
      simpa using hs
  rw [this, card_map, card_powersetCard, card_univ, Fintype.card_fin]

/-- Non-vacuity: among `n < 8`, exactly `choose 3 2 = 3` make two odd steps in three. -/
example : ((range 8).filter
    (fun n => (univ.filter (fun i : Fin 3 => word 3 n i = true)).card = 2)).card = 3 := by
  decide +kernel

end CollatzConjecture.ParityWordCount
