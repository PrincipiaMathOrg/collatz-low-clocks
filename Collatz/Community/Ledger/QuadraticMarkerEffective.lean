import Mathlib

/-!
# Effective exclusion of the square-marker word (finite form)

Part A is an effective, finite version of the integer difference recursion of
anton's note n-3023bb8cb1 (QuadraticClock): if integers `W 0, …, W J` satisfy
`v^(b+a j) (W j - C) = u^(b+a j) W (j+1)` for `j < J`, with `u` even, `v` odd,
coprime, `0 < u ≤ v`, `C` odd, then the iterated differences `D n j` are
`u^(Lx n j)` times an odd integer as long as `j + 2n + 1 ≤ J`, and a size
bound then gives an explicit inequality.

Part B applies it to Rossi's square-marker block word (block `k` is `12` iff
`k ≡ 1 mod 4` or `k = 4q²+3`, `q ≥ 1`) through the block recursion
`8 v(k+1) = 9 v k - c k` (notes/swarm/gap1221.md §1). Result: an integer
following the word for `K ≥ 144` blocks has
`v 0 ≥ 2^(32 (⌊√K⌋/6 - 1)^2)`, i.e. `log₂ v₀ ≥ (8/9) K - O(√K)`.
-/

namespace QuadraticMarkerEffective

/-! ## Part A: the abstract difference recursion -/

section Abstract

variable (u v : ℤ) (a b : ℕ) (W : ℕ → ℤ)

/-- Iterated twisted differences. -/
def D : ℕ → ℕ → ℤ
  | 0, j => W j
  | n + 1, j => v ^ (a * n) * D n (j + 1) - u ^ (a * n) * D n j

/-- The 2-adic exponent `L(n,j) = n(b + a(j+n-1))`, defined recursively. -/
def Lx : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j => b + a * j + a * n + Lx n (j + 1)

/-- Partial sums of the gaps `b + a i`. -/
def S : ℕ → ℕ
  | 0 => 0
  | m + 1 => S m + (b + a * m)

lemma Lx_succ_right (n j : ℕ) : Lx a b n (j + 1) = Lx a b n j + a * n := by
  induction n generalizing j with
  | zero => simp [Lx]
  | succ n ih =>
    simp only [Lx]
    rw [ih (j + 1), ih j]
    ring

lemma Lx_closed (n j : ℕ) : Lx a b n j + a * n = n * b + a * n * j + a * n * n := by
  induction n generalizing j with
  | zero => simp [Lx]
  | succ n ih =>
    simp only [Lx]
    have := ih (j + 1)
    nlinarith [this]

variable {u v a b W}

/-- Identity (2) of n-3023bb8cb1, finite form. -/
lemma key (C : ℤ) {J : ℕ}
    (hW : ∀ j < J, v ^ (b + a * j) * (W j - C) = u ^ (b + a * j) * W (j + 1)) :
    ∀ n j, j + n + 2 ≤ J →
      v ^ (b + a * j) * v ^ a * D u v a W (n + 1) j =
        u ^ (b + a * j) * u ^ (a * n) *
          (u ^ a * D u v a W n (j + 2) - v ^ a * D u v a W n (j + 1)) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have h0 := hW j (by omega)
    have h1 := hW (j + 1) (by omega)
    rw [show b + a * (j + 1) = (b + a * j) + a by ring, pow_add, pow_add] at h1
    simp only [D, mul_zero, pow_zero, one_mul]
    linear_combination h1 - v ^ a * h0
  | succ n ih =>
    intro j hj
    have i0 := ih j (by omega)
    have i1 := ih (j + 1) (by omega)
    rw [show b + a * (j + 1) = (b + a * j) + a by ring, pow_add, pow_add] at i1
    simp only [D] at i0 i1 ⊢
    rw [show a * (n + 1) = a * n + a by ring, pow_add, pow_add]
    linear_combination v ^ (a * n) * i1 - u ^ (a * n) * u ^ a * i0


/-- Valuation statement: `D n j = u^(Lx n j) * Z` with `Z` odd, for `j + 2n + 1 ≤ J`. -/
lemma odd_factor (C : ℤ) {J : ℕ} (hu : Even u) (hu0 : u ≠ 0) (hv : Odd v)
    (hcop : IsCoprime u v) (hC : Odd C) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hW : ∀ j < J, v ^ (b + a * j) * (W j - C) = u ^ (b + a * j) * W (j + 1)) :
    ∀ n j, j + 2 * n + 1 ≤ J → ∃ Z : ℤ, Odd Z ∧ D u v a W n j = u ^ (Lx a b n j) * Z := by
  intro n
  induction n with
  | zero =>
    intro j hj
    refine ⟨W j, ?_, by simp [D, Lx]⟩
    have h := hW j (by omega)
    have hE : Even (u ^ (b + a * j) * W (j + 1)) :=
      (Int.even_pow.mpr ⟨hu, by omega⟩).mul_right _
    rw [← h, Int.even_mul] at hE
    rcases hE with hE | hE
    · exact absurd hE (Int.not_even_iff_odd.mpr (hv.pow))
    · have := hE.add_odd hC
      simpa using this
  | succ n ih =>
    intro j hj
    obtain ⟨Z1, hZ1, e1⟩ := ih (j + 1) (by omega)
    obtain ⟨Z2, hZ2, e2⟩ := ih (j + 2) (by omega)
    have hk := key C hW n j (by omega)
    rw [e1, e2, show j + 2 = (j + 1) + 1 by ring, Lx_succ_right] at hk
    set L := Lx a b n (j + 1)
    set O := u ^ (a + a * n) * Z2 - v ^ a * Z1 with hO
    have hOodd : Odd O := by
      have : Even (u ^ (a + a * n) * Z2) :=
        (Int.even_pow.mpr ⟨hu, by omega⟩).mul_right _
      exact Even.sub_odd this (hv.pow.mul hZ1)
    have hLx : Lx a b (n + 1) j = b + a * j + a * n + L := rfl
    have hk' : v ^ (b + a * j + a) * D u v a W (n + 1) j =
        u ^ (Lx a b (n + 1) j) * O := by
      rw [hLx, hO, pow_add v]
      rw [hk]
      ring
    have hdvd : u ^ (Lx a b (n + 1) j) ∣ D u v a W (n + 1) j := by
      have h1 : u ^ (Lx a b (n + 1) j) ∣ v ^ (b + a * j + a) * D u v a W (n + 1) j :=
        ⟨O, hk'⟩
      exact (IsCoprime.pow hcop).dvd_of_dvd_mul_left h1
    obtain ⟨Z, hZ⟩ := hdvd
    refine ⟨Z, ?_, hZ⟩
    rw [hZ] at hk'
    have hne : u ^ (Lx a b (n + 1) j) ≠ 0 := pow_ne_zero _ hu0
    have : v ^ (b + a * j + a) * Z = O := by
      apply mul_left_cancel₀ hne
      linear_combination hk'
    rw [← this] at hOodd
    exact (Int.odd_mul.mp hOodd).2

/-- Growth bound for `W`, denominators cleared. -/
lemma W_bound (C : ℤ) {J : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hW : ∀ j < J, v ^ (b + a * j) * (W j - C) = u ^ (b + a * j) * W (j + 1)) :
    ∀ j ≤ J, u ^ (S a b j) * |W j| ≤ (1 + |W 0| + |C|) * 2 ^ j * v ^ (S a b j) := by
  intro j
  induction j with
  | zero => intro _; simp [S]; linarith [abs_nonneg C]
  | succ j ih =>
    intro hj
    have h := hW j (by omega)
    have ih := ih (by omega)
    set M := 1 + |W 0| + |C| with hM
    have hCM : |C| ≤ M := by have := abs_nonneg (W 0); linarith
    have hM0 : 0 ≤ M := le_trans (abs_nonneg C) hCM
    have hv0 : 0 < v := lt_of_lt_of_le hu huv
    have hug : 0 < u ^ (b + a * j) := pow_pos hu _
    have hvg : 0 < v ^ (b + a * j) := pow_pos hv0 _
    have huS : 0 ≤ u ^ (S a b j) := (pow_pos hu _).le
    have hSle : u ^ (S a b j) ≤ v ^ (S a b j) := pow_le_pow_left₀ hu.le huv _
    have h2 : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have key1 : u ^ (S a b (j + 1)) * |W (j + 1)| =
        v ^ (b + a * j) * (u ^ (S a b j) * |W j - C|) := by
      have : u ^ (b + a * j) * |W (j + 1)| = v ^ (b + a * j) * |W j - C| := by
        rw [← abs_of_pos hug, ← abs_of_pos hvg, ← abs_mul, ← abs_mul, h]
      simp only [S, pow_add]
      linear_combination u ^ (S a b j) * this
    have key2 : u ^ (S a b j) * |W j - C| ≤ u ^ (S a b j) * |W j| + u ^ (S a b j) * |C| := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) huS
    have key3 : u ^ (S a b j) * |C| ≤ v ^ (S a b j) * (M * 2 ^ j) := by
      apply mul_le_mul hSle (by nlinarith) (abs_nonneg _) (pow_pos hv0 _).le
    rw [key1]
    have : u ^ (S a b j) * |W j - C| ≤ 2 * (M * 2 ^ j * v ^ (S a b j)) := by
      nlinarith
    calc v ^ (b + a * j) * (u ^ (S a b j) * |W j - C|)
        ≤ v ^ (b + a * j) * (2 * (M * 2 ^ j * v ^ (S a b j))) :=
          mul_le_mul_of_nonneg_left this hvg.le
      _ = M * 2 ^ (j + 1) * v ^ (S a b (j + 1)) := by simp only [S, pow_add]; ring

/-- Growth bound for the differences. -/
lemma D_bound (C : ℤ) {J : ℕ} (hu : 0 < u) (huv : u ≤ v)
    (hW : ∀ j < J, v ^ (b + a * j) * (W j - C) = u ^ (b + a * j) * W (j + 1)) :
    ∀ n j, j + n ≤ J → u ^ (S a b (j + n)) * |D u v a W n j| ≤
      (1 + |W 0| + |C|) * 2 ^ (j + 2 * n) * v ^ (S a 0 n + S a b (j + n)) := by
  intro n
  induction n with
  | zero => intro j hj; simpa [D, S] using W_bound C hu huv hW j (by omega)
  | succ n ih =>
    intro j hj
    set M := 1 + |W 0| + |C| with hM
    have hv0 : 0 < v := lt_of_lt_of_le hu huv
    have i1 := ih (j + 1) (by omega)
    have i0 := ih j (by omega)
    rw [show j + 1 + n = j + (n + 1) by ring] at i1
    have e1 : S a b (j + (n + 1)) = S a b (j + n) + (b + a * (j + n)) := by
      rw [show j + (n + 1) = (j + n) + 1 by ring]; rfl
    have e0 : S a 0 (n + 1) = S a 0 n + a * n := by simp [S]
    set A := u ^ (S a b (j + n))
    set g := b + a * (j + n)
    have hA : 0 ≤ A := (pow_pos hu _).le
    have hug : 0 ≤ u ^ (a * n) := (pow_pos hu _).le
    have hvg : 0 ≤ v ^ (a * n) := (pow_pos hv0 _).le
    have hu2 : 0 ≤ u ^ g := (pow_pos hu _).le
    have hle1 : u ^ (a * n) ≤ v ^ (a * n) := pow_le_pow_left₀ hu.le huv _
    have hle2 : u ^ g ≤ v ^ g := pow_le_pow_left₀ hu.le huv _
    have hB : 0 ≤ M * 2 ^ (j + 2 * n) * v ^ (S a 0 n + S a b (j + n)) := by
      have : 0 ≤ M := by positivity
      positivity
    have tri : |D u v a W (n + 1) j| ≤
        v ^ (a * n) * |D u v a W n (j + 1)| + u ^ (a * n) * |D u v a W n j| := by
      simp only [D]
      calc _ ≤ |v ^ (a * n) * D u v a W n (j + 1)| + |u ^ (a * n) * D u v a W n j| :=
            abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hug, abs_of_nonneg hvg]
    -- term 1
    have t1 : u ^ (S a b (j + (n + 1))) * (v ^ (a * n) * |D u v a W n (j + 1)|) ≤
        v ^ (a * n) * (M * 2 ^ (j + 1 + 2 * n) * v ^ (S a 0 n + S a b (j + (n + 1)))) := by
      have := mul_le_mul_of_nonneg_left i1 hvg
      linarith [this]
    -- term 2
    have t2 : u ^ (S a b (j + (n + 1))) * (u ^ (a * n) * |D u v a W n j|) ≤
        v ^ g * v ^ (a * n) * (M * 2 ^ (j + 2 * n) * v ^ (S a 0 n + S a b (j + n))) := by
      rw [e1, pow_add]
      have hp : u ^ g * u ^ (a * n) ≤ v ^ g * v ^ (a * n) :=
        mul_le_mul hle2 hle1 hug (pow_pos hv0 _).le
      have := mul_le_mul hp i0 (by positivity) (by positivity)
      linarith [this]
    have hpos : 0 ≤ u ^ (S a b (j + (n + 1))) := (pow_pos hu _).le
    calc u ^ (S a b (j + (n + 1))) * |D u v a W (n + 1) j|
        ≤ u ^ (S a b (j + (n + 1))) *
            (v ^ (a * n) * |D u v a W n (j + 1)| + u ^ (a * n) * |D u v a W n j|) :=
          mul_le_mul_of_nonneg_left tri hpos
      _ ≤ v ^ (a * n) * (M * 2 ^ (j + 1 + 2 * n) * v ^ (S a 0 n + S a b (j + (n + 1)))) +
          v ^ g * v ^ (a * n) * (M * 2 ^ (j + 2 * n) * v ^ (S a 0 n + S a b (j + n))) := by
          rw [mul_add]; exact add_le_add t1 t2
      _ ≤ M * 2 ^ (j + 2 * (n + 1)) * v ^ (S a 0 (n + 1) + S a b (j + (n + 1))) := by
          rw [e0, e1]
          have hM0 : 0 ≤ M := by positivity
          have hX : 0 ≤ M * 2 ^ (j + 2 * n) * v ^ (a * n) * v ^ (S a 0 n) *
              v ^ (S a b (j + n)) * v ^ g := by positivity
          have expand : ∀ x : ℕ, (2 : ℤ) ^ (j + 1 + 2 * n) = 2 * 2 ^ (j + 2 * n) := by
            intro _; rw [show j + 1 + 2 * n = (j + 2 * n) + 1 by ring, pow_succ]; ring
          rw [expand 0, show j + 2 * (n + 1) = (j + 2 * n) + 2 by ring, pow_add,
            show S a 0 n + a * n + (S a b (j + n) + g) =
              S a 0 n + S a b (j + n) + g + a * n by ring,
            show S a 0 n + (S a b (j + n) + g) = S a 0 n + S a b (j + n) + g by ring]
          simp only [pow_add] at hX ⊢
          nlinarith [hX]

/-- Main abstract inequality. -/
theorem abstract_bound (C : ℤ) {J : ℕ} (hu : Even u) (hupos : 0 < u) (huv : u ≤ v)
    (hv : Odd v) (hcop : IsCoprime u v) (hC : Odd C) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hW : ∀ j < J, v ^ (b + a * j) * (W j - C) = u ^ (b + a * j) * W (j + 1))
    (n j : ℕ) (hj : j + 2 * n + 1 ≤ J) :
    u ^ (Lx a b n j + S a b (j + n)) ≤
      (1 + |W 0| + |C|) * 2 ^ (j + 2 * n) * v ^ (S a 0 n + S a b (j + n)) := by
  obtain ⟨Z, hZ, hD⟩ := odd_factor C hu hupos.ne' hv hcop hC ha hb hW n j hj
  have hb' := D_bound C hupos huv hW n j (by omega)
  have hZ1 : 1 ≤ |Z| := Int.one_le_abs (by rintro rfl; simp at hZ)
  have hL : u ^ (Lx a b n j) ≤ |D u v a W n j| := by
    rw [hD, abs_mul, abs_of_pos (pow_pos hupos _)]
    nlinarith [pow_pos hupos (Lx a b n j)]
  calc u ^ (Lx a b n j + S a b (j + n)) = u ^ (S a b (j + n)) * u ^ (Lx a b n j) := by
        rw [pow_add]; ring
    _ ≤ u ^ (S a b (j + n)) * |D u v a W n j| :=
        mul_le_mul_of_nonneg_left hL (pow_pos hupos _).le
    _ ≤ _ := hb'

end Abstract

/-! ## Part B: Rossi's square-marker word -/

open Classical in
/-- Rossi's square-marker block word (gap1221 §5, first gap not dropped):
block `k` is `12` (value `1`) iff `k ≡ 1 mod 4` or `k = 4q²+3` with `q ≥ 1`. -/
noncomputable def alfred (k : ℕ) : ℕ :=
  if k % 4 = 1 ∨ ∃ q ∈ Finset.Icc 1 k, 4 * q ^ 2 + 3 = k then 1 else 0

/-- Periodic background `[k ≡ 1 mod 4]`. -/
def bg (k : ℕ) : ℤ := if k % 4 = 1 then 1 else 0

/-- `F4 k = Σ_{l<4} 8^l 9^(3-l) bg (k+l)`. -/
def F4 (k : ℕ) : ℤ :=
  if k % 4 = 0 then 648 else if k % 4 = 1 then 729 else if k % 4 = 2 then 512 else 576

/-- Marker positions `P j = 4(j+1)²+3`. -/
def P (j : ℕ) : ℕ := 4 * (j + 1) ^ 2 + 3

lemma F4_step (k : ℕ) : 8 * F4 (k + 1) = 9 * F4 k - 2465 * bg k := by
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
  have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases this with h | h | h | h <;> simp [F4, bg, h, h1]

lemma alfred_le_one (k : ℕ) : alfred k ≤ 1 := by
  unfold alfred; split_ifs <;> simp

lemma P_succ (j : ℕ) : P (j + 1) = P j + 1 + (8 * j + 11) := by unfold P; ring

lemma P_mono {i j : ℕ} (h : i ≤ j) : P i ≤ P j := by
  unfold P
  have : (i + 1) ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

lemma alfred_P (j : ℕ) : (alfred (P j) : ℤ) = 1 ∧ bg (P j) = 0 := by
  have hm : P j % 4 = 3 := by unfold P; omega
  refine ⟨?_, by simp [bg, hm]⟩
  have : alfred (P j) = 1 := by
    have hh : P j % 4 = 1 ∨ ∃ q ∈ Finset.Icc 1 (P j), 4 * q ^ 2 + 3 = P j :=
      Or.inr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by unfold P; nlinarith⟩, rfl⟩
    unfold alfred
    split_ifs; rfl
  simp [this]

lemma alfred_between (j k : ℕ) (h1 : P j < k) (h2 : k < P (j + 1)) :
    (alfred k : ℤ) = bg k := by
  have hno : ¬ ∃ q ∈ Finset.Icc 1 k, 4 * q ^ 2 + 3 = k := by
    rintro ⟨q, _, hq⟩
    unfold P at h1 h2
    have a1 : j + 1 < q := by
      by_contra hc
      have : q ^ 2 ≤ (j + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have a2 : q < j + 1 + 1 := by
      by_contra hc
      have : (j + 1 + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    omega
  have hn : k % 4 ≠ 1 → ¬(k % 4 = 1 ∨ ∃ q ∈ Finset.Icc 1 k, 4 * q ^ 2 + 3 = k) :=
    fun h hh => hh.elim h hno
  by_cases h : k % 4 = 1
  · have hy : k % 4 = 1 ∨ ∃ q ∈ Finset.Icc 1 k, 4 * q ^ 2 + 3 = k := Or.inl h
    unfold alfred bg
    split_ifs; rfl
  · have hn' := hn h
    unfold alfred bg
    split_ifs; rfl

section Orbit

variable (v : ℕ → ℤ) (K : ℕ)

/-- `Y k = 2465 v k - F4 k`: the orbit with the periodic background removed. -/
def Y (k : ℕ) : ℤ := 2465 * v k - F4 k

/-- `Wq j = 9 Y (P j)`: the orbit sampled at the markers. -/
def Wq (j : ℕ) : ℤ := 9 * Y v (P j)

variable {v K}

lemma Y_step (hrec : ∀ k < K, 8 * v (k + 1) = 9 * v k - alfred k) (k : ℕ) (hk : k < K) :
    8 * Y v (k + 1) = 9 * Y v k - 2465 * ((alfred k : ℤ) - bg k) := by
  unfold Y
  linear_combination 2465 * hrec k hk - F4_step k

lemma Y_run (hrec : ∀ k < K, 8 * v (k + 1) = 9 * v k - alfred k) (j : ℕ)
    (hj : P (j + 1) ≤ K) :
    ∀ m ≤ 8 * j + 11, 8 ^ m * Y v (P j + 1 + m) = 9 ^ m * Y v (P j + 1) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    have hPs := P_succ j
    have hs := Y_step hrec (P j + 1 + m) (by omega)
    rw [alfred_between j (P j + 1 + m) (by omega) (by omega), sub_self, mul_zero,
      sub_zero] at hs
    rw [show P j + 1 + (m + 1) = P j + 1 + m + 1 by ring, pow_succ, pow_succ]
    linear_combination 8 ^ m * hs + 9 * ih

lemma Wq_rec (hrec : ∀ k < K, 8 * v (k + 1) = 9 * v k - alfred k) (j : ℕ)
    (hj : P (j + 1) ≤ K) :
    (9 : ℤ) ^ (12 + 8 * j) * (Wq v j - 2465) = 8 ^ (12 + 8 * j) * Wq v (j + 1) := by
  have r := Y_run hrec j hj (8 * j + 11) le_rfl
  have hPs := P_succ j
  have s := Y_step hrec (P j) (by omega)
  rw [(alfred_P j).1, (alfred_P j).2] at s
  unfold Wq
  rw [hPs, show 12 + 8 * j = (8 * j + 11) + 1 by ring, pow_succ, pow_succ]
  linear_combination (-(9 : ℤ) ^ (8 * j + 11) * 9) * s - 72 * r

lemma orbit_pos (hrec : ∀ k < K, 8 * v (k + 1) = 9 * v k - alfred k) (hv0 : 1 ≤ v 0) :
    ∀ k ≤ K, 1 ≤ v k ∧ 8 ^ k * v k ≤ 9 ^ k * v 0 := by
  intro k
  induction k with
  | zero => intro _; simp [hv0]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hr := hrec k (by omega)
    have hc : (alfred k : ℤ) ≤ 1 := by exact_mod_cast alfred_le_one k
    have hc0 : (0 : ℤ) ≤ alfred k := by positivity
    refine ⟨by linarith, ?_⟩
    have h8 : (0 : ℤ) ≤ 8 ^ k := by positivity
    calc (8 : ℤ) ^ (k + 1) * v (k + 1) = 8 ^ k * (8 * v (k + 1)) := by ring
      _ ≤ 8 ^ k * (9 * v k) := by rw [hr]; exact mul_le_mul_of_nonneg_left (by linarith) h8
      _ = 9 * (8 ^ k * v k) := by ring
      _ ≤ 9 * (9 ^ k * v 0) := by linarith
      _ = 9 ^ (k + 1) * v 0 := by ring

lemma S_closed (m : ℕ) : S 8 12 m = 4 * m ^ 2 + 8 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [S, ih]; ring

lemma S0_closed (m : ℕ) : S 8 0 m + 4 * m = 4 * m ^ 2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [S]; nlinarith [ih]

/-- **Effective form, explicit.** If integers `v 0, …, v K` with `v 0 ≥ 1` satisfy the
block recursion `8 v(k+1) = 9 v k - c k` of the square-marker word for `k < K`, and
`4(3n+2)²+3 ≤ K`, then
`8^(32n²+20n+7) ≤ (2466·8^7 + 22185·9^7) · v 0 · 2^(3n) · 9^(20n²+12n)`. -/
theorem alfred_effective (hrec : ∀ k < K, 8 * v (k + 1) = 9 * v k - alfred k)
    (hv0 : 1 ≤ v 0) (n : ℕ) (hK : P (3 * n + 1) ≤ K) :
    (8 : ℤ) ^ (32 * n ^ 2 + 20 * n) * 8 ^ 7 ≤
      (2466 * 8 ^ 7 + 22185 * 9 ^ 7) * v 0 * 2 ^ (3 * n) * 9 ^ (20 * n ^ 2 + 12 * n) := by
  have hW : ∀ j < 3 * n + 1, (9 : ℤ) ^ (12 + 8 * j) * (Wq v j - 2465) =
      8 ^ (12 + 8 * j) * Wq v (j + 1) := fun j hj =>
    Wq_rec hrec j (le_trans (P_mono (by omega)) hK)
  have main := abstract_bound (u := 8) (v := 9) (a := 8) (b := 12) (W := Wq v) 2465
    (by decide) (by norm_num) (by norm_num) (by decide) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    (by decide) (by norm_num) (by norm_num) hW n n (by omega)
  have e1 : Lx 8 12 n n + S 8 12 (n + n) = 32 * n ^ 2 + 20 * n := by
    have := Lx_closed 8 12 n n
    rw [S_closed]
    nlinarith [this]
  have e2 : S 8 0 n + S 8 12 (n + n) = 20 * n ^ 2 + 12 * n := by
    have := S0_closed n
    rw [S_closed]
    nlinarith [this]
  rw [e1, e2, show n + 2 * n = 3 * n by ring] at main
  -- bound the constant
  have h7 : 7 ≤ K := le_trans (by unfold P; nlinarith) hK
  obtain ⟨hv7, hv7b⟩ := orbit_pos hrec hv0 7 h7
  have hW0 : Wq v 0 = 9 * (2465 * v 7 - 576) := by
    simp [Wq, Y, P, F4]
  have hM : (8 : ℤ) ^ 7 * (1 + |Wq v 0| + |(2465 : ℤ)|) ≤ (2466 * 8 ^ 7 + 22185 * 9 ^ 7) * v 0 := by
    rw [hW0, abs_of_nonneg (by linarith)]
    norm_num at hv7b ⊢
    nlinarith
  have hpos : (0 : ℤ) ≤ 2 ^ (3 * n) * 9 ^ (20 * n ^ 2 + 12 * n) := by positivity
  calc (8 : ℤ) ^ (32 * n ^ 2 + 20 * n) * 8 ^ 7
      ≤ (1 + |Wq v 0| + |(2465 : ℤ)|) * 2 ^ (3 * n) * 9 ^ (20 * n ^ 2 + 12 * n) * 8 ^ 7 :=
        mul_le_mul_of_nonneg_right main (by norm_num)
    _ = 8 ^ 7 * (1 + |Wq v 0| + |(2465 : ℤ)|) * (2 ^ (3 * n) * 9 ^ (20 * n ^ 2 + 12 * n)) := by
        ring
    _ ≤ (2466 * 8 ^ 7 + 22185 * 9 ^ 7) * v 0 * (2 ^ (3 * n) * 9 ^ (20 * n ^ 2 + 12 * n)) :=
        mul_le_mul_of_nonneg_right hM hpos
    _ = _ := by ring

/-- **Clean form.** Under the same hypotheses with `n ≥ 1`: `2^(32 n²) ≤ v 0`. -/
theorem alfred_pow_two (hrec : ∀ k < K, 8 * v (k + 1) = 9 * v k - alfred k)
    (hv0 : 1 ≤ v 0) (n : ℕ) (hn : 1 ≤ n) (hK : P (3 * n + 1) ≤ K) :
    (2 : ℤ) ^ (32 * n ^ 2) ≤ v 0 := by
  have h := alfred_effective hrec hv0 n hK
  have h8 : (8 : ℤ) ^ (32 * n ^ 2 + 20 * n) * 8 ^ 7 = 2 ^ (96 * n ^ 2 + 60 * n + 21) := by
    rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have h9 : (9 : ℤ) ^ (20 * n ^ 2 + 12 * n) ≤ 2 ^ (64 * n ^ 2 + 39 * n) := by
    calc (9 : ℤ) ^ (20 * n ^ 2 + 12 * n) = (9 ^ 20) ^ (n ^ 2) * (9 ^ 12) ^ n := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
      _ ≤ (2 ^ 64) ^ (n ^ 2) * (2 ^ 39) ^ n := by
          apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
            (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
      _ = 2 ^ (64 * n ^ 2 + 39 * n) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hC : (2466 * 8 ^ 7 + 22185 * 9 ^ 7 : ℤ) ≤ 2 ^ 37 := by norm_num
  have hv0' : (0 : ℤ) ≤ v 0 := by linarith
  have h2 : (2 : ℤ) ^ (96 * n ^ 2 + 60 * n + 21) ≤ v 0 * 2 ^ (64 * n ^ 2 + 42 * n + 37) := by
    rw [← h8]
    calc _ ≤ (2466 * 8 ^ 7 + 22185 * 9 ^ 7) * v 0 * 2 ^ (3 * n) * 9 ^ (20 * n ^ 2 + 12 * n) := h
      _ ≤ 2 ^ 37 * v 0 * 2 ^ (3 * n) * 2 ^ (64 * n ^ 2 + 39 * n) := by
          apply mul_le_mul _ h9 (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hC hv0'
      _ = v 0 * 2 ^ (64 * n ^ 2 + 42 * n + 37) := by
          rw [mul_comm (2 ^ 37 : ℤ), mul_assoc, mul_assoc, ← pow_add, ← pow_add]; ring_nf
  have h3 : (2 : ℤ) ^ (32 * n ^ 2) * 2 ^ (64 * n ^ 2 + 42 * n + 37) ≤
      2 ^ (96 * n ^ 2 + 60 * n + 21) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  exact le_of_mul_le_mul_right (le_trans h3 h2) (by positivity)

/-- **In terms of the number of blocks.** For `K ≥ 144`:
`v 0 ≥ 2^(32 (⌊√K⌋/6 - 1)²)`, i.e. `log₂ v₀ ≥ (8/9)K - O(√K)`. -/
theorem alfred_blocks (hrec : ∀ k < K, 8 * v (k + 1) = 9 * v k - alfred k)
    (hv0 : 1 ≤ v 0) (hK : 144 ≤ K) :
    (2 : ℤ) ^ (32 * (Nat.sqrt K / 6 - 1) ^ 2) ≤ v 0 := by
  set s := Nat.sqrt K
  have hs : 12 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hsK : s * s ≤ K := Nat.sqrt_le K
  set n := s / 6 - 1
  have hn : 1 ≤ n := by omega
  have h6 : 6 * (n + 1) ≤ s := by omega
  apply alfred_pow_two hrec hv0 n hn
  unfold P
  have : (6 * (n + 1)) * (6 * (n + 1)) ≤ s * s := Nat.mul_le_mul h6 h6
  nlinarith

end Orbit

/-- **Statement on odd itineraries.** Let `x` be odd at the even sites `0, 2, …, 2K`,
`x 0 ≥ 1`, with odd-to-odd steps `2^(e i) x(i+1) = 3 x i + 1` whose gaps follow the
square-marker word: `e(2k) = 2 - c k`, `e(2k+1) = 1 + c k` for `k < K`. Then for
`K ≥ 144`, `(x 0 + 7)/2 ≥ 2^(32 (⌊√K⌋/6 - 1)²)`. -/
theorem itinerary_blocks (x : ℕ → ℤ) (K : ℕ) (hx0 : 1 ≤ x 0)
    (hodd : ∀ k ≤ K, Odd (x (2 * k)))
    (hstep : ∀ k < K, 2 ^ (2 - alfred k) * x (2 * k + 1) = 3 * x (2 * k) + 1 ∧
      2 ^ (1 + alfred k) * x (2 * k + 2) = 3 * x (2 * k + 1) + 1)
    (hK : 144 ≤ K) :
    (2 : ℤ) ^ (32 * (Nat.sqrt K / 6 - 1) ^ 2) ≤ (x 0 + 7) / 2 := by
  have hrec : ∀ k < K, 8 * ((x (2 * (k + 1)) + 7) / 2) =
      9 * ((x (2 * k) + 7) / 2) - alfred k := by
    intro k hk
    obtain ⟨a1, a2⟩ := hstep k hk
    obtain ⟨m, hm⟩ := hodd k (by omega)
    obtain ⟨m', hm'⟩ := hodd (k + 1) (by omega)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hm' ⊢
    have hc := alfred_le_one k
    rcases Nat.lt_or_ge (alfred k) 1 with h | h
    · have h0 : alfred k = 0 := by omega
      rw [h0] at a1 a2 ⊢
      norm_num at a1 a2 ⊢
      omega
    · have h1 : alfred k = 1 := by omega
      rw [h1] at a1 a2 ⊢
      norm_num at a1 a2 ⊢
      omega
  have := alfred_blocks (v := fun k => (x (2 * k) + 7) / 2) hrec (by simp; omega) hK
  simpa using this

end QuadraticMarkerEffective
