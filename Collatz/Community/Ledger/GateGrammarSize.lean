import Collatz.Community.Ledger.GateGrammarClass

/-!
# Gate grammar size link: even steps force q to grow

Notation of findings n-644a48b091 and `GateGrammarClass`.  If z follows the parity word w for
n = |w| steps to T^[n] z = X(k) = 89 + 1296 k, every point T^[i] z (1 ≤ i ≤ n) is at least 89,
v < k and 2^q (z+1) = 3^(q+2) t(v) with t(v) = 17 + 243 v, then with e = n - o even steps
and o odd steps
  (179/90)^e (2/3)^o ≤ (27/16) (3/2)^q        (`size_link`),
hence 3^-(o+q+3) ≤ (1/6) (4/25)^e              (`measure_le`, via 2^27 > 3^17),
and any finite set of such k below 3^M has at most 3^M · min(3^-(o+q+3), (1/6)(4/25)^e) + 1
elements (`class_count`).  The hypothesis q ≥ 77 is not needed.
Proof of the size link: in u = x + 1 each reverse odd step is u ↦ 2u/3 and each reverse even
step is u ↦ 2u - 1, which is at least (179/90) u once u ≥ 90 (`grow`); and 16 t(v) ≤ 3 (X(k) + 1)
when v < k.
-/

namespace CollatzConjecture.GateGrammarSize

open Function
open GateGrammarClass (wordOf ones zeros step_odd step_even ones_add_zeros)

/-- Reverse growth along a word: (T^[n] z + 1) 179^e 2^o ≤ (z + 1) 90^e 3^o. -/
theorem grow (w : List Bool) : ∀ z, wordOf z w.length = w →
    (∀ i, 1 ≤ i → i ≤ w.length → 89 ≤ shortcutStep^[i] z) →
    (shortcutStep^[w.length] z + 1) * 179 ^ zeros w * 2 ^ ones w ≤
      (z + 1) * 90 ^ zeros w * 3 ^ ones w := by
  induction w with
  | nil => intro z _ _; simp [zeros, ones]
  | cons b w ih =>
    intro z hw big
    simp only [List.length_cons, wordOf, List.cons.injEq] at hw
    obtain ⟨hb, hw⟩ := hw
    have tail : ∀ i, 1 ≤ i → i ≤ w.length → 89 ≤ shortcutStep^[i] (shortcutStep z) := by
      intro i h1 h2
      have := big (i + 1) (by omega) (by simp; omega)
      rwa [iterate_succ_apply] at this
    have e := ih (shortcutStep z) hw tail
    have y89 : 89 ≤ shortcutStep z := by
      have := big 1 le_rfl (by simp)
      simpa using this
    rw [List.length_cons, iterate_succ_apply]
    set y := shortcutStep z
    set R := shortcutStep^[w.length] y
    cases b with
    | true =>
      have hz : z % 2 = 1 := by simpa using hb
      have s : 2 * y = 3 * z + 1 := step_odd hz
      simp only [ones, zeros, pow_succ]
      have h3 : 3 * (z + 1) = 2 * (y + 1) := by omega
      calc (R + 1) * 179 ^ zeros w * (2 ^ ones w * 2)
          = 2 * ((R + 1) * 179 ^ zeros w * 2 ^ ones w) := by ring
        _ ≤ 2 * ((y + 1) * 90 ^ zeros w * 3 ^ ones w) := Nat.mul_le_mul_left 2 e
        _ = (2 * (y + 1)) * 90 ^ zeros w * 3 ^ ones w := by ring
        _ = (3 * (z + 1)) * 90 ^ zeros w * 3 ^ ones w := by rw [h3]
        _ = (z + 1) * 90 ^ zeros w * (3 ^ ones w * 3) := by ring
    | false =>
      have hz : z % 2 = 0 := by
        have : ¬ z % 2 = 1 := by simpa using hb
        omega
      have s : 2 * y = z := step_even hz
      simp only [ones, zeros, pow_succ]
      have h90 : 179 * (y + 1) ≤ 90 * (z + 1) := by omega
      calc (R + 1) * (179 ^ zeros w * 179) * 2 ^ ones w
          = 179 * ((R + 1) * 179 ^ zeros w * 2 ^ ones w) := by ring
        _ ≤ 179 * ((y + 1) * 90 ^ zeros w * 3 ^ ones w) := Nat.mul_le_mul_left 179 e
        _ = (179 * (y + 1)) * (90 ^ zeros w * 3 ^ ones w) := by ring
        _ ≤ (90 * (z + 1)) * (90 ^ zeros w * 3 ^ ones w) := Nat.mul_le_mul_right _ h90
        _ = (z + 1) * (90 ^ zeros w * 90) * 3 ^ ones w := by ring

/-- The size link in integers: 16 · 179^e 2^o 2^q ≤ 27 · 3^q 90^e 3^o. -/
theorem size_link_nat (w : List Bool) (q : ℕ) {k v z : ℕ}
    (hw : wordOf z w.length = w) (hx : shortcutStep^[w.length] z = 89 + 1296 * k)
    (big : ∀ i, 1 ≤ i → i ≤ w.length → 89 ≤ shortcutStep^[i] z)
    (hv : v < k) (hg : 2 ^ q * (z + 1) = 3 ^ (q + 2) * (17 + 243 * v)) :
    16 * 179 ^ zeros w * 2 ^ ones w * 2 ^ q ≤ 27 * 3 ^ q * 90 ^ zeros w * 3 ^ ones w := by
  have g := grow w z hw big
  rw [hx] at g
  set X1 := 89 + 1296 * k + 1 with hX1
  have ht : 16 * (17 + 243 * v) ≤ 3 * X1 := by omega
  have hpos : 0 < X1 := by omega
  have chain : X1 * (16 * 179 ^ zeros w * 2 ^ ones w * 2 ^ q) ≤
      X1 * (27 * 3 ^ q * 90 ^ zeros w * 3 ^ ones w) := by
    calc X1 * (16 * 179 ^ zeros w * 2 ^ ones w * 2 ^ q)
        = 16 * 2 ^ q * (X1 * 179 ^ zeros w * 2 ^ ones w) := by ring
      _ ≤ 16 * 2 ^ q * ((z + 1) * 90 ^ zeros w * 3 ^ ones w) := Nat.mul_le_mul_left _ g
      _ = 16 * (2 ^ q * (z + 1)) * 90 ^ zeros w * 3 ^ ones w := by ring
      _ = 16 * (3 ^ (q + 2) * (17 + 243 * v)) * 90 ^ zeros w * 3 ^ ones w := by rw [hg]
      _ = 9 * 3 ^ q * (16 * (17 + 243 * v)) * (90 ^ zeros w * 3 ^ ones w) := by ring
      _ ≤ 9 * 3 ^ q * (3 * X1) * (90 ^ zeros w * 3 ^ ones w) := by gcongr
      _ = X1 * (27 * 3 ^ q * 90 ^ zeros w * 3 ^ ones w) := by ring
  exact Nat.le_of_mul_le_mul_left chain hpos

/-- The size link as rationals: (179/90)^(n-o) (2/3)^o ≤ (27/16) (3/2)^q. -/
theorem size_link (w : List Bool) (q : ℕ) {k v z : ℕ}
    (hw : wordOf z w.length = w) (hx : shortcutStep^[w.length] z = 89 + 1296 * k)
    (big : ∀ i, 1 ≤ i → i ≤ w.length → 89 ≤ shortcutStep^[i] z)
    (hv : v < k) (hg : 2 ^ q * (z + 1) = 3 ^ (q + 2) * (17 + 243 * v)) :
    ((179 : ℚ) / 90) ^ (w.length - ones w) * ((2 : ℚ) / 3) ^ ones w ≤
      27 / 16 * ((3 : ℚ) / 2) ^ q := by
  have hz : w.length - ones w = zeros w := by have := ones_add_zeros w; omega
  rw [hz]
  have h := size_link_nat w q hw hx big hv hg
  have hq : (16 * 179 ^ zeros w * 2 ^ ones w * 2 ^ q : ℚ) ≤
      27 * 3 ^ q * 90 ^ zeros w * 3 ^ ones w := by exact_mod_cast h
  rw [div_pow, div_pow, div_pow]
  have p1 : (0 : ℚ) < 90 ^ zeros w := by positivity
  have p2 : (0 : ℚ) < 3 ^ ones w := by positivity
  have p3 : (0 : ℚ) < 2 ^ q := by positivity
  first
    | (rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
       nlinarith [hq])
    | (rw [div_mul_div_comm, mul_div_assoc', div_le_div_iff (by positivity) (by positivity)]
       nlinarith [hq])
    | (field_simp
       nlinarith [hq])

/-- Arithmetic core of the measure bound, in atoms x = 179^e, y = 90^e, u = 25^e, s = 4^e,
a = 2^o, b = 3^o, c = 2^q, d = 3^q. -/
theorem measure_core (x y u s a b c d : ℕ) (hy : 0 < y) (hb0 : 0 < b) (hc0 : 0 < c)
    (h : (16 * x * a * c) ^ 27 ≤ (27 * d * y * b) ^ 27)
    (hxy : u ^ 10 * y ^ 27 ≤ s ^ 10 * x ^ 27) (hb : b ^ 17 ≤ a ^ 27) (hd : d ^ 17 ≤ c ^ 27) :
    (6 * u) ^ 10 ≤ (s * b * d * 27) ^ 10 := by
  have h' : 16 ^ 27 * x ^ 27 * a ^ 27 * c ^ 27 ≤ 27 ^ 27 * d ^ 27 * y ^ 27 * b ^ 27 := by
    simpa only [mul_pow] using h
  have K : 0 < 27 ^ 27 * y ^ 27 * b ^ 27 * c ^ 27 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hy 27)) (pow_pos hb0 27))
      (pow_pos hc0 27)
  refine Nat.le_of_mul_le_mul_right ?_ K
  calc (6 * u) ^ 10 * (27 ^ 27 * y ^ 27 * b ^ 27 * c ^ 27)
      = 6 ^ 10 * 27 ^ 27 * (u ^ 10 * y ^ 27) * b ^ 27 * c ^ 27 := by ring
    _ ≤ 6 ^ 10 * 27 ^ 27 * (s ^ 10 * x ^ 27) * b ^ 27 * c ^ 27 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hxy))
    _ = 6 ^ 10 * 27 ^ 27 * s ^ 10 * x ^ 27 * c ^ 27 * b ^ 10 * b ^ 17 := by ring
    _ ≤ 6 ^ 10 * 27 ^ 27 * s ^ 10 * x ^ 27 * c ^ 27 * b ^ 10 * a ^ 27 := Nat.mul_le_mul_left _ hb
    _ = (6 ^ 10 * 27 ^ 27) * (s ^ 10 * x ^ 27 * c ^ 27 * b ^ 10 * a ^ 27) := by ring
    _ ≤ (27 ^ 10 * 16 ^ 27) * (s ^ 10 * x ^ 27 * c ^ 27 * b ^ 10 * a ^ 27) :=
        Nat.mul_le_mul_right _ (by norm_num)
    _ = 27 ^ 10 * s ^ 10 * b ^ 10 * (16 ^ 27 * x ^ 27 * a ^ 27 * c ^ 27) := by ring
    _ ≤ 27 ^ 10 * s ^ 10 * b ^ 10 * (27 ^ 27 * d ^ 27 * y ^ 27 * b ^ 27) := Nat.mul_le_mul_left _ h'
    _ = 27 ^ 10 * s ^ 10 * b ^ 10 * 27 ^ 27 * y ^ 27 * b ^ 27 * d ^ 10 * d ^ 17 := by ring
    _ ≤ 27 ^ 10 * s ^ 10 * b ^ 10 * 27 ^ 27 * y ^ 27 * b ^ 27 * d ^ 10 * c ^ 27 :=
        Nat.mul_le_mul_left _ hd
    _ = (s * b * d * 27) ^ 10 * (27 ^ 27 * y ^ 27 * b ^ 27 * c ^ 27) := by ring

theorem pow_swap (a b e : ℕ) : (a ^ 10 * b ^ 27) ^ e = (a ^ e) ^ 10 * (b ^ e) ^ 27 := by
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 10 e, Nat.mul_comm 27 e]

theorem pow17 (n : ℕ) : (3 ^ n) ^ 17 ≤ (2 ^ n) ^ 27 := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm n 17, Nat.mul_comm n 27, pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) n

/-- The measure bound in integers: the size link forces 6 · 25^e ≤ 4^e · 3^(o+q+3),
i.e. 3^-(o+q+3) ≤ (1/6) (4/25)^e.  Uses 2^27 > 3^17 (log 3 / log (3/2) > 27/10). -/
theorem measure_nat (e o q : ℕ)
    (h : 16 * 179 ^ e * 2 ^ o * 2 ^ q ≤ 27 * 3 ^ q * 90 ^ e * 3 ^ o) :
    6 * 25 ^ e ≤ 4 ^ e * 3 ^ (o + q + 3) := by
  have hxy : (25 ^ e) ^ 10 * (90 ^ e) ^ 27 ≤ (4 ^ e) ^ 10 * (179 ^ e) ^ 27 := by
    rw [← pow_swap, ← pow_swap]
    exact Nat.pow_le_pow_left (by norm_num) e
  have core := measure_core (179 ^ e) (90 ^ e) (25 ^ e) (4 ^ e) (2 ^ o) (3 ^ o) (2 ^ q) (3 ^ q)
    (by positivity) (by positivity) (by positivity) (Nat.pow_le_pow_left h 27) hxy
    (pow17 o) (pow17 q)
  have e3 : 4 ^ e * 3 ^ (o + q + 3) = 4 ^ e * 3 ^ o * 3 ^ q * 27 := by
    rw [pow_add, pow_add]; ring
  rw [e3]
  first
    | exact (Nat.pow_le_pow_iff_left (by norm_num : (10 : ℕ) ≠ 0)).mp core
    | exact le_of_pow_le_pow_left (by norm_num : (10 : ℕ) ≠ 0) (by positivity) core

/-- The measure bound as rationals: 3^-(o+q+3) ≤ (1/6) (4/25)^(n-o). -/
theorem measure_le (w : List Bool) (q : ℕ) {k v z : ℕ}
    (hw : wordOf z w.length = w) (hx : shortcutStep^[w.length] z = 89 + 1296 * k)
    (big : ∀ i, 1 ≤ i → i ≤ w.length → 89 ≤ shortcutStep^[i] z)
    (hv : v < k) (hg : 2 ^ q * (z + 1) = 3 ^ (q + 2) * (17 + 243 * v)) :
    (1 : ℚ) / 3 ^ (ones w + q + 3) ≤ 1 / 6 * ((4 : ℚ) / 25) ^ (w.length - ones w) := by
  have hz : w.length - ones w = zeros w := by have := ones_add_zeros w; omega
  rw [hz]
  have hm := measure_nat (zeros w) (ones w) q (size_link_nat w q hw hx big hv hg)
  have hq : (6 * 25 ^ zeros w : ℚ) ≤ 4 ^ zeros w * 3 ^ (ones w + q + 3) := by exact_mod_cast hm
  have eq : (1 : ℚ) / 6 * ((4 : ℚ) / 25) ^ zeros w = 4 ^ zeros w / (6 * 25 ^ zeros w) := by
    rw [div_pow]
    first | ring | field_simp
  rw [eq, le_div_iff₀ (by positivity)]
  calc (1 : ℚ) / 3 ^ (ones w + q + 3) * (6 * 25 ^ zeros w)
      ≤ 1 / 3 ^ (ones w + q + 3) * (4 ^ zeros w * 3 ^ (ones w + q + 3)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 4 ^ zeros w := by field_simp

/-- Points below N in one residue class mod m: at most N / m + 1. -/
theorem card_class_le (S : Finset ℕ) (N m r : ℕ)
    (hS : ∀ k ∈ S, k < N ∧ k % m = r) : S.card ≤ N / m + 1 := by
  have h := Finset.card_le_card_of_injOn (fun k => k / m) (t := Finset.range (N / m + 1))
    (by
      intro a ha
      have ha' : a ∈ S := by simpa using ha
      have := (hS a ha').1
      simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
      have : a / m ≤ N / m := Nat.div_le_div_right this.le
      omega)
    (by
      intro a ha b hb hab
      have ha' : a ∈ S := by simpa using ha
      have hb' : b ∈ S := by simpa using hb
      have e1 := Nat.div_add_mod a m
      have e2 := Nat.div_add_mod b m
      have r1 := (hS a ha').2
      have r2 := (hS b hb').2
      have hab' : a / m = b / m := hab
      rw [hab', r1] at e1
      rw [r2] at e2
      calc a = m * (b / m) + r := e1.symm
        _ = b := e2)
  simpa using h

/-- Finite class-measure bound of n-644a48b091: every finite set of k < 3^M that host a gate
solution for the word w and height q (all reverse intermediates ≥ 89, v < k) has at most
3^M · min(3^-(o+q+3), (1/6)(4/25)^(n-o)) + 1 elements.  The hypothesis q ≥ 77 is not needed. -/
theorem class_count (w : List Bool) (q M : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, k < 3 ^ M ∧ ∃ v z, wordOf z w.length = w ∧
      shortcutStep^[w.length] z = 89 + 1296 * k ∧
      (∀ i, 1 ≤ i → i ≤ w.length → 89 ≤ shortcutStep^[i] z) ∧ v < k ∧
      2 ^ q * (z + 1) = 3 ^ (q + 2) * (17 + 243 * v)) :
    (S.card : ℚ) ≤ 3 ^ M * min ((1 : ℚ) / 3 ^ (ones w + q + 3))
      (1 / 6 * ((4 : ℚ) / 25) ^ (w.length - ones w)) + 1 := by
  rcases S.eq_empty_or_nonempty with hE | ⟨k₀, hk₀⟩
  · subst hE
    have : (0 : ℚ) ≤ min ((1 : ℚ) / 3 ^ (ones w + q + 3))
        (1 / 6 * ((4 : ℚ) / 25) ^ (w.length - ones w)) :=
      le_min (by positivity) (by positivity)
    have h3 : (0 : ℚ) ≤ 3 ^ M := by positivity
    simp only [Finset.card_empty, Nat.cast_zero]
    linarith [mul_nonneg h3 this]
  obtain ⟨_, v₀, z₀, hw₀, hx₀, big₀, hv₀, hg₀⟩ := hS k₀ hk₀
  rw [min_eq_left (measure_le w q hw₀ hx₀ big₀ hv₀ hg₀)]
  have hc := card_class_le S (3 ^ M) (3 ^ (ones w + q + 3)) (k₀ % 3 ^ (ones w + q + 3)) (by
    intro k hk
    obtain ⟨hlt, v, z, hw, hx, _, _, hg⟩ := hS k hk
    exact ⟨hlt, GateGrammarClass.same_class w q hw hx hg hw₀ hx₀ hg₀⟩)
  have hd : ((3 ^ M / 3 ^ (ones w + q + 3) : ℕ) : ℚ) ≤ (3 ^ M : ℚ) / 3 ^ (ones w + q + 3) := by
    exact_mod_cast Nat.cast_div_le
  calc (S.card : ℚ) ≤ ((3 ^ M / 3 ^ (ones w + q + 3) + 1 : ℕ) : ℚ) := by exact_mod_cast hc
    _ = ((3 ^ M / 3 ^ (ones w + q + 3) : ℕ) : ℚ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    _ ≤ (3 ^ M : ℚ) / 3 ^ (ones w + q + 3) + 1 := by linarith
    _ = 3 ^ M * (1 / 3 ^ (ones w + q + 3)) + 1 := by ring

#print axioms size_link
#print axioms measure_le
#print axioms class_count

end CollatzConjecture.GateGrammarSize
