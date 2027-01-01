import Collatz.Community.Ledger.OrbitUnionPacking

/-! # The packing recursion (7) of n-28c7da5f4f for the shortcut map

`T (2a) = a`, `T (2a+1) = 3a+2`. For `N` seeds, every finite `A` in the union of their orbits with
all points below `2^k` satisfies, for every `a`,

  `A.card ≤ k * N.card + #{s ⊆ range k : a < s.card}
            + #{y ∈ (A.filter low).image T^[k]}`,  with every such `y < 2 * 3^a`
                                                               (`shortcut_packing`).

The middle term is the number of parity words of length `k` with more than `a` odd letters
(`card_high_le`, via the parity-vector injection `parity_inj`: equal first `k` parities force
congruence mod `2^k`). The last term lies in the orbit union below `2 * 3^a` (`low_drop`), so the
recursion can be iterated, as in n-28c7da5f4f §6. -/

namespace CollatzConjecture.OrbitPackingShortcut

open Classical OrbitUnionPacking

/-- The shortcut map `T(2a)=a`, `T(2a+1)=3a+2`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The set of odd dates among the first `k` steps. -/
noncomputable def oddDates (k x : ℕ) : Finset ℕ := (Finset.range k).filter (fun i => T^[i] x % 2 = 1)

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by simp [T, h]
theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by simp [T, h]

/-- Equal first `k` parities force congruence mod `2^k`. -/
theorem parity_inj : ∀ k x y, (∀ i < k, T^[i] x % 2 = T^[i] y % 2) → x % 2 ^ k = y % 2 ^ k := by
  intro k
  induction k with
  | zero => intro x y _; simp [Nat.mod_one]
  | succ k ih =>
    intro x y h
    have h0 : x % 2 = y % 2 := by simpa using h 0 (by omega)
    have hT := ih (T x) (T y) (fun i hi => by
      have := h (i + 1) (by omega)
      simpa [Function.iterate_succ_apply] using this)
    rw [Nat.pow_succ]
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := by omega
      rw [T_even hx, T_even hy] at hT
      have ex : x = 2 * (x / 2) := by omega
      have ey : y = 2 * (y / 2) := by omega
      rw [ex, ey, mul_comm (2 ^ k) 2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hT]
    · have hy : y % 2 = 1 := by omega
      rw [T_odd hx, T_odd hy] at hT
      -- (3x+1)/2 = 3u+2 with x = 2u+1
      have ex : x = 2 * (x / 2) + 1 := by omega
      have ey : y = 2 * (y / 2) + 1 := by omega
      have hx' : (3 * x + 1) / 2 = 3 * (x / 2) + 2 := by omega
      have hy' : (3 * y + 1) / 2 = 3 * (y / 2) + 2 := by omega
      rw [hx', hy'] at hT
      have h3 : 3 * (x / 2) % 2 ^ k = 3 * (y / 2) % 2 ^ k := by
        have := Nat.ModEq.add_right_cancel' 2 hT
        exact this
      have hcop : Nat.Coprime 3 (2 ^ k) := Nat.Coprime.pow_right _ (by norm_num)
      have hu : x / 2 % 2 ^ k = y / 2 % 2 ^ k :=
        Nat.ModEq.cancel_left_of_coprime hcop.symm h3
      have key : (2 * (x / 2) + 1) % (2 * 2 ^ k) = (2 * (y / 2) + 1) % (2 * 2 ^ k) := by
        have hxx := Nat.div_add_mod (x / 2) (2 ^ k)
        have hyy := Nat.div_add_mod (y / 2) (2 ^ k)
        have hlt : 2 * (x / 2 % 2 ^ k) + 1 < 2 * 2 ^ k := by
          have := Nat.mod_lt (x / 2) (Nat.two_pow_pos k); omega
        have e1 : 2 * (x / 2) + 1 = (2 * (x / 2 % 2 ^ k) + 1) + (2 * 2 ^ k) * (x / 2 / 2 ^ k) := by
          nlinarith [hxx]
        have e2 : 2 * (y / 2) + 1 = (2 * (x / 2 % 2 ^ k) + 1) + (2 * 2 ^ k) * (y / 2 / 2 ^ k) := by
          rw [hu]; nlinarith [hyy]
        rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
      rw [mul_comm (2 ^ k) 2]
      rw [ex, ey] at *
      convert key using 2 <;> omega

/-- Points below `2^k` are determined by their odd dates among the first `k` steps. -/
theorem oddDates_inj (k : ℕ) {x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : oddDates k x = oddDates k y) : x = y := by
  have hp : ∀ i < k, T^[i] x % 2 = T^[i] y % 2 := by
    intro i hi
    have hiff : T^[i] x % 2 = 1 ↔ T^[i] y % 2 = 1 := by
      have := congrArg (fun s => i ∈ s) h
      simpa [oddDates, hi] using this
    omega
  have := parity_inj k x y hp
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- **High points.** Below `2^k`, at most `#{s ⊆ range k : a < s.card}` points have more than `a`
odd dates among their first `k` steps. -/
theorem card_high_le (k a : ℕ) (A : Finset ℕ) (hA : ∀ x ∈ A, x < 2 ^ k) :
    (A.filter (fun x => a < (oddDates k x).card)).card
      ≤ ((Finset.range k).powerset.filter (fun s => a < s.card)).card := by
  apply Finset.card_le_card_of_injOn (oddDates k)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _, hx.2⟩
  · intro x hx y hy e
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    exact oddDates_inj k (hA x hx.1) (hA y hy.1) e

/-- One step: `2 (T x + 1) ≤ c (x + 1) + 1` with `c = 3` at odd `x`, `c = 1` at even `x`. -/
theorem T_succ_le (x : ℕ) : 2 * (T x + 1) ≤ (if x % 2 = 1 then 3 else 1) * (x + 1) + 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [T_even h]; simp [h]; omega
  · rw [T_odd h]; simp [h]; omega

/-- **Drop.** `2^k (T^k x + 1) ≤ 3^j (x + 2^k)` where `j` is the number of odd dates. -/
theorem iterate_le : ∀ k x, 2 ^ k * (T^[k] x + 1) ≤ 3 ^ (oddDates k x).card * (x + 2 ^ k) := by
  intro k
  induction k with
  | zero =>
    intro x
    have h1 := Nat.one_le_pow (oddDates 0 x).card 3 (by norm_num)
    simp only [pow_zero, Function.iterate_zero, id_eq, one_mul]
    nlinarith
  | succ k ih =>
    intro x
    have hdates : (oddDates (k + 1) x).card
        = (oddDates k (T x)).card + (if x % 2 = 1 then 1 else 0) := by
      have e : oddDates (k + 1) x
          = ((oddDates k (T x)).map ⟨(· + 1), add_left_injective 1⟩) ∪
            (if x % 2 = 1 then {0} else ∅) := by
        ext i
        simp only [oddDates, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hi, hodd⟩
          rcases i with _ | i
          · right; simp at hodd; simp [hodd]
          · left; exact ⟨i, ⟨by omega, by simpa [Function.iterate_succ_apply] using hodd⟩, rfl⟩
        · rintro (⟨i', ⟨hi', hodd⟩, rfl⟩ | h)
          · exact ⟨by omega, by simpa [Function.iterate_succ_apply] using hodd⟩
          · split_ifs at h with hx
            · simp at h; subst h; exact ⟨by omega, by simpa using hx⟩
            · simp at h
      rw [e]
      split_ifs with hx
      · rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_singleton]
        rw [Finset.disjoint_singleton_right, Finset.mem_map]
        rintro ⟨i, _, hi⟩
        simp at hi
      · simp
    have h1 := ih (T x)
    have h2 := T_succ_le x
    rw [Function.iterate_succ_apply, hdates, pow_succ 2 k]
    split_ifs at h2 ⊢ with hx
    · -- odd: 2(Tx+1) ≤ 3(x+1)+1, so T x + 2^k ≤ (3/2)(x + 2^(k+1)) roughly
      have h3 : 2 * (T x + 2 ^ k) ≤ 3 * (x + 2 ^ k * 2) := by nlinarith [Nat.one_le_two_pow (n := k)]
      calc 2 ^ k * 2 * (T^[k] (T x) + 1) = 2 * (2 ^ k * (T^[k] (T x) + 1)) := by ring
        _ ≤ 2 * (3 ^ (oddDates k (T x)).card * (T x + 2 ^ k)) := by omega
        _ = 3 ^ (oddDates k (T x)).card * (2 * (T x + 2 ^ k)) := by ring
        _ ≤ 3 ^ (oddDates k (T x)).card * (3 * (x + 2 ^ k * 2)) :=
            Nat.mul_le_mul_left _ h3
        _ = 3 ^ ((oddDates k (T x)).card + 1) * (x + 2 ^ k * 2) := by ring
    · have h3 : 2 * (T x + 2 ^ k) ≤ x + 2 ^ k * 2 := by nlinarith [Nat.one_le_two_pow (n := k)]
      calc 2 ^ k * 2 * (T^[k] (T x) + 1) = 2 * (2 ^ k * (T^[k] (T x) + 1)) := by ring
        _ ≤ 2 * (3 ^ (oddDates k (T x)).card * (T x + 2 ^ k)) := by omega
        _ = 3 ^ (oddDates k (T x)).card * (2 * (T x + 2 ^ k)) := by ring
        _ ≤ 3 ^ (oddDates k (T x)).card * (x + 2 ^ k * 2) := Nat.mul_le_mul_left _ h3
        _ = 3 ^ ((oddDates k (T x)).card + 0) * (x + 2 ^ k * 2) := by ring

/-- **Low points drop.** Below `2^k` with at most `a` odd dates, `T^k x < 2 * 3^a`. -/
theorem low_drop {k a x : ℕ} (hx : x < 2 ^ k) (ha : (oddDates k x).card ≤ a) :
    T^[k] x < 2 * 3 ^ a := by
  have h := iterate_le k x
  have h3 : 3 ^ (oddDates k x).card ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have : 2 ^ k * (T^[k] x + 1) ≤ 2 ^ k * (2 * 3 ^ a) := by
    calc 2 ^ k * (T^[k] x + 1) ≤ 3 ^ (oddDates k x).card * (x + 2 ^ k) := h
      _ ≤ 3 ^ a * (2 * 2 ^ k) := Nat.mul_le_mul h3 (by omega)
      _ = 2 ^ k * (2 * 3 ^ a) := by ring
  have := Nat.le_of_mul_le_mul_left this hpos
  omega

/-- **The packing recursion (7) for the shortcut map.** -/
theorem shortcut_packing (N : Finset ℕ) (k a : ℕ) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x ∈ UnionOrb T N) (hlt : ∀ x ∈ A, x < 2 ^ k) :
    A.card ≤ k * N.card + ((Finset.range k).powerset.filter (fun s => a < s.card)).card
      + ((A.filter (fun x => ¬ a < (oddDates k x).card)).image T^[k]).card
    ∧ ∀ y ∈ (A.filter (fun x => ¬ a < (oddDates k x).card)).image T^[k],
        y ∈ UnionOrb T N ∧ y < 2 * 3 ^ a := by
  constructor
  · have h : A.card ≤ k * N.card + (A.filter (fun x => a < (oddDates k x).card)).card
        + ((A.filter (fun x => ¬ a < (oddDates k x).card)).image T^[k]).card := by
      convert packing_step T N k (fun x => a < (oddDates k x).card) A hA
    have h2 := card_high_le k a A hlt
    omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨unionOrb_iterate T (hA x (Finset.mem_filter.mp hx).1) k, ?_⟩
    rw [Finset.mem_filter] at hx
    exact low_drop (hlt x hx.1) (by omega)

end CollatzConjecture.OrbitPackingShortcut
