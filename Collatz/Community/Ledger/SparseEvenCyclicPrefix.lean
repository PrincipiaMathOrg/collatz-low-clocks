import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Cyclic-prefix sparse even gate obstruction (lean-27007f432de1).
   Verification/formalization of kelvinleung n-dfd76b3b1a, not a new
   mechanism.  For a periodic binary word of period H with K ones, some
   rotation has H * (ones in every prefix of length j) >= K * j
   (cycle lemma, via a minimum of the circular partial sums).  If
   2^H <= 3^K and the parity word of x = 1 + 27q satisfies that prefix
   condition, then T^j x >= x for j <= H, and the sparse even gate
   c = 10 + 288q satisfies c < 196609 * T^j c for every j <= H + 5.
   The q/word bijection, the rotation-preimage count
   H * #{good q} >= Nat.choose H K, and the OriginalSparseEvenCriterion
   composition are explicit external links; no callback is discharged. -/

namespace SparseEvenCyclicPrefix

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => T (iter n x)

def oddCount : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, x => oddCount n x + (if iter n x % 2 = 1 then 1 else 0)

theorem iter_add (a b x : Nat) : iter (a + b) x = iter b (iter a x) := by
  induction b with
  | zero => simp [iter]
  | succ b ih =>
      have h : a + (b + 1) = (a + b) + 1 := by omega
      rw [h]
      show T (iter (a + b) x) = T (iter b (iter a x))
      rw [ih]

theorem two_mul_T_ge (y : Nat) :
    (if y % 2 = 1 then 3 * y else y) <= 2 * T y := by
  unfold T
  by_cases h : y % 2 = 0
  · rw [if_pos h]
    have h1 : ¬ y % 2 = 1 := by omega
    rw [if_neg h1]
    omega
  · rw [if_neg h]
    have h1 : y % 2 = 1 := by omega
    rw [if_pos h1]
    omega

theorem pow_two_mul_iter_ge (n x : Nat) :
    3 ^ oddCount n x * x <= 2 ^ n * iter n x := by
  induction n with
  | zero => simp [iter, oddCount]
  | succ n ih =>
      have hstep := two_mul_T_ge (iter n x)
      by_cases hpar : iter n x % 2 = 1
      · rw [if_pos hpar] at hstep
        have hoc : oddCount (n + 1) x = oddCount n x + 1 := by
          show oddCount n x + (if iter n x % 2 = 1 then 1 else 0) = _
          rw [if_pos hpar]
        rw [hoc, pow_succ]
        show 3 ^ oddCount n x * 3 * x <= 2 ^ (n + 1) * T (iter n x)
        rw [pow_succ]
        calc 3 ^ oddCount n x * 3 * x = 3 * (3 ^ oddCount n x * x) := by ring
          _ <= 3 * (2 ^ n * iter n x) := Nat.mul_le_mul_left 3 ih
          _ = 2 ^ n * (3 * iter n x) := by ring
          _ <= 2 ^ n * (2 * T (iter n x)) := Nat.mul_le_mul_left _ hstep
          _ = 2 ^ n * 2 * T (iter n x) := by ring
      · rw [if_neg hpar] at hstep
        have hoc : oddCount (n + 1) x = oddCount n x := by
          show oddCount n x + (if iter n x % 2 = 1 then 1 else 0) = _
          rw [if_neg hpar]; simp
        rw [hoc]
        show 3 ^ oddCount n x * x <= 2 ^ (n + 1) * T (iter n x)
        rw [pow_succ]
        calc 3 ^ oddCount n x * x <= 2 ^ n * iter n x := ih
          _ <= 2 ^ n * (2 * T (iter n x)) := Nat.mul_le_mul_left _ hstep
          _ = 2 ^ n * 2 * T (iter n x) := by ring

theorem pow_le_of_prefix {H K j o : Nat} (hH : 0 < H)
    (hHK : 2 ^ H <= 3 ^ K) (hpre : K * j <= H * o) : 2 ^ j <= 3 ^ o := by
  by_contra hlt
  push Not at hlt
  have h1 : (3 ^ o) ^ H < (2 ^ j) ^ H :=
    Nat.pow_lt_pow_left hlt (by omega)
  have h2 : (2 ^ j) ^ H <= (3 ^ o) ^ H := by
    rw [← pow_mul, ← pow_mul]
    calc 2 ^ (j * H) = 2 ^ (H * j) := by ring_nf
      _ = (2 ^ H) ^ j := by rw [pow_mul]
      _ <= (3 ^ K) ^ j := Nat.pow_le_pow_left hHK j
      _ = 3 ^ (K * j) := by rw [pow_mul]
      _ <= 3 ^ (H * o) := Nat.pow_le_pow_right (by norm_num) hpre
      _ = 3 ^ (o * H) := by ring_nf
  omega

theorem iter_ge_of_prefix {H K j x : Nat} (hH : 0 < H)
    (hHK : 2 ^ H <= 3 ^ K) (hpre : K * j <= H * oddCount j x) :
    x <= iter j x := by
  have hpow : 2 ^ j <= 3 ^ oddCount j x := pow_le_of_prefix hH hHK hpre
  have hlower := pow_two_mul_iter_ge j x
  have hmul : 2 ^ j * x <= 2 ^ j * iter j x :=
    le_trans (Nat.mul_le_mul_right x hpow) hlower
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by norm_num) j)

/-- Ones of `w` in the length-`j` interval starting at `m`. -/
def onesFrom (w : Nat -> Bool) : Nat -> Nat -> Nat
  | _, 0 => 0
  | m, j + 1 => onesFrom w m j + (if w (m + j) then 1 else 0)

/-- Circular partial sum: increment `H - K` at a one, `-K` at a zero. -/
def score (w : Nat -> Bool) (H K : Nat) : Nat -> Int
  | 0 => 0
  | n + 1 => score w H K n + (if w n then (H : Int) - K else -(K : Int))

theorem score_eq (w : Nat -> Bool) (H K m j : Nat) :
    score w H K (m + j) - score w H K m
      = (H : Int) * onesFrom w m j - (K : Int) * j := by
  induction j with
  | zero => simp [onesFrom]
  | succ j ih =>
      have hstep : score w H K (m + (j + 1))
          = score w H K (m + j)
            + (if w (m + j) then (H : Int) - K else -(K : Int)) := by
        have h : m + (j + 1) = (m + j) + 1 := by omega
        rw [h]
        rfl
      rw [hstep]
      unfold onesFrom
      push_cast
      show score w H K (m + j)
            + (if w (m + j) then (H : Int) - K else -(K : Int))
            - score w H K m
          = (H : Int) * (onesFrom w m j + (if w (m + j) then 1 else 0))
            - (K : Int) * (j + 1)
      by_cases hw : w (m + j)
      · rw [if_pos hw, if_pos hw]
        push_cast
        linarith [ih]
      · rw [if_neg hw, if_neg hw]
        push_cast
        linarith [ih]

theorem score_period (w : Nat -> Bool) {H K : Nat}
    (hper : ∀ n, w (n + H) = w n) (htot : onesFrom w 0 H = K) :
    ∀ n, score w H K (n + H) = score w H K n := by
  have hH0 : score w H K H = 0 := by
    have h := score_eq w H K 0 H
    simp [htot] at h
    have h0 : score w H K 0 = 0 := rfl
    rw [h0] at h
    ring_nf at h
    linarith [h]
  intro n
  induction n with
  | zero => show score w H K (0 + H) = score w H K 0; simp [hH0, score]
  | succ n ih =>
      have h1 : (n + 1) + H = (n + H) + 1 := by omega
      rw [h1]
      show score w H K (n + H)
            + (if w (n + H) then (H : Int) - K else -(K : Int))
          = score w H K (n + 1)
      rw [hper n, ih]
      rfl

theorem exists_min_le (f : Nat -> Int) (H : Nat) :
    ∃ m, m <= H ∧ ∀ n, n <= H -> f m <= f n := by
  induction H with
  | zero => exact ⟨0, le_refl 0, fun n hn => by
      have : n = 0 := by omega
      rw [this]⟩
  | succ H ih =>
      obtain ⟨m, hm, hmin⟩ := ih
      by_cases hle : f m <= f (H + 1)
      · exact ⟨m, by omega, fun n hn => by
          by_cases hnH : n <= H
          · exact hmin n hnH
          · have : n = H + 1 := by omega
            rw [this]; exact hle⟩
      · exact ⟨H + 1, le_refl _, fun n hn => by
          by_cases hnH : n <= H
          · exact le_trans (le_of_not_ge hle) (hmin n hnH)
          · have : n = H + 1 := by omega
            rw [this]⟩

/-- Cycle lemma: some rotation of a periodic binary word has
    `K * j <= H * (ones in every length-j prefix)`, for all `j <= H`. -/
theorem exists_good_rotation (w : Nat -> Bool) {H K : Nat}
    (hper : ∀ n, w (n + H) = w n) (htot : onesFrom w 0 H = K) :
    ∃ m, m <= H ∧ ∀ j, j <= H -> K * j <= H * onesFrom w m j := by
  obtain ⟨m, hm, hmin⟩ := exists_min_le (score w H K) H
  refine ⟨m, hm, fun j hj => ?_⟩
  have hge : score w H K m <= score w H K (m + j) := by
    by_cases hle : m + j <= H
    · exact hmin (m + j) hle
    · have hdecomp : m + j = (m + j - H) + H := by omega
      rw [hdecomp, score_period w hper htot (m + j - H)]
      exact hmin (m + j - H) (by omega)
  have hformula := score_eq w H K m j
  have hnonneg : (0 : Int) <= (H : Int) * onesFrom w m j - (K : Int) * j := by
    rw [← hformula]; linarith [hge]
  have hcast : ((K * j : Nat) : Int) <= ((H * onesFrom w m j : Nat) : Int) := by
    push_cast
    linarith [hnonneg]
  exact_mod_cast hcast

theorem oddCount_eq_onesFrom {w : Nat -> Bool} {m x : Nat}
    (hpar : ∀ i, (iter i x % 2 = 1) = w (m + i)) :
    ∀ j, oddCount j x = onesFrom w m j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      show oddCount j x + (if iter j x % 2 = 1 then 1 else 0)
          = onesFrom w m j + (if w (m + j) then 1 else 0)
      rw [ih]
      by_cases h1 : iter j x % 2 = 1
      · have hw : w (m + j) = true := by rw [← hpar j]; exact h1
        simp [h1, hw]
      · have hw : ¬ w (m + j) = true := by
          intro hw; apply h1; rw [hpar j]; exact hw
        simp [h1, hw]

theorem T_even2 (a b r : Nat) : T (2 * a + (2 * b) * r) = a + b * r := by
  have h : 2 * a + (2 * b) * r = 2 * (a + b * r) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [h]
  unfold T
  simp

theorem T_odd2 (a b r : Nat) :
    T ((2 * a + 1) + (2 * b) * r) = (3 * a + 2) + (3 * b) * r := by
  have h : (2 * a + 1) + (2 * b) * r = 2 * (a + b * r) + 1 := by
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [h]
  unfold T
  simp [Nat.mul_assoc]
  omega

theorem gate_steps (q : Nat) :
    iter 1 (10 + 288 * q) = 5 + 144 * q
    ∧ iter 2 (10 + 288 * q) = 8 + 216 * q
    ∧ iter 3 (10 + 288 * q) = 4 + 108 * q
    ∧ iter 4 (10 + 288 * q) = 2 + 54 * q
    ∧ iter 5 (10 + 288 * q) = 1 + 27 * q := by
  have h1 : iter 1 (10 + 288 * q) = 5 + 144 * q := T_even2 5 144 q
  have h2 : iter 2 (10 + 288 * q) = 8 + 216 * q := by
    show T (iter 1 (10 + 288 * q)) = 8 + 216 * q
    rw [h1]; exact T_odd2 2 72 q
  have h3 : iter 3 (10 + 288 * q) = 4 + 108 * q := by
    show T (iter 2 (10 + 288 * q)) = 4 + 108 * q
    rw [h2]; exact T_even2 4 108 q
  have h4 : iter 4 (10 + 288 * q) = 2 + 54 * q := by
    show T (iter 3 (10 + 288 * q)) = 2 + 54 * q
    rw [h3]; exact T_even2 2 54 q
  have h5 : iter 5 (10 + 288 * q) = 1 + 27 * q := by
    show T (iter 4 (10 + 288 * q)) = 1 + 27 * q
    rw [h4]; exact T_even2 1 27 q
  exact ⟨h1, h2, h3, h4, h5⟩

theorem gate_first_five (q : Nat) :
    iter 5 (10 + 288 * q) = 1 + 27 * q := (gate_steps q).2.2.2.2

theorem gate_iter_le_five_ge (q j : Nat) (hj : j <= 5) :
    1 + 27 * q <= iter j (10 + 288 * q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := gate_steps q
  match j, hj with
  | 0, _ => show 1 + 27 * q <= 10 + 288 * q; omega
  | 1, _ => rw [h1]; omega
  | 2, _ => rw [h2]; omega
  | 3, _ => rw [h3]; omega
  | 4, _ => rw [h4]; omega
  | 5, _ => rw [h5]
  | j + 6, hj => omega

/-- Sparse even gate obstruction: under the cyclic-prefix condition on
    the parity word of `x = 1 + 27q`, every forward clock `j <= H + 5`
    keeps the lower arm strictly overpriced. -/
theorem gate_overpriced {H K q : Nat} (hH : 0 < H)
    (hHK : 2 ^ H <= 3 ^ K)
    (hpre : ∀ j, j <= H -> K * j <= H * oddCount j (1 + 27 * q)) :
    ∀ j, j <= H + 5 -> 10 + 288 * q < 196609 * iter j (10 + 288 * q) := by
  intro j hj
  have hx : 1 + 27 * q <= iter j (10 + 288 * q) := by
    by_cases hj5 : j <= 5
    · exact gate_iter_le_five_ge q j hj5
    · obtain ⟨r, hr⟩ : ∃ r, j = 5 + r := ⟨j - 5, by omega⟩
      rw [hr, iter_add, gate_first_five]
      exact iter_ge_of_prefix hH hHK (hpre r (by omega))
  have hprice : 10 + 288 * q < 196609 * (1 + 27 * q) := by
    nlinarith [Nat.zero_le q]
  exact lt_of_lt_of_le hprice (Nat.mul_le_mul_left 196609 hx)

/-- Consumer: a good rotation whose word is the parity word of
    `1 + 27q` gives the gate obstruction.  The counting of such `q`
    (word bijection + at most `H` rotation preimages) is the explicit
    external link to `H * #{good q} >= Nat.choose H K`. -/
theorem gate_overpriced_of_rotation {w : Nat -> Bool} {H K q m : Nat}
    (hH : 0 < H) (hHK : 2 ^ H <= 3 ^ K)
    (hgood : ∀ j, j <= H -> K * j <= H * onesFrom w m j)
    (hpar : ∀ i, (iter i (1 + 27 * q) % 2 = 1) = w (m + i)) :
    ∀ j, j <= H + 5 -> 10 + 288 * q < 196609 * iter j (10 + 288 * q) := by
  apply gate_overpriced hH hHK
  intro j hj
  rw [oddCount_eq_onesFrom hpar j]
  exact hgood j hj

#print axioms exists_good_rotation
#print axioms gate_overpriced
#print axioms gate_overpriced_of_rotation

end SparseEvenCyclicPrefix
