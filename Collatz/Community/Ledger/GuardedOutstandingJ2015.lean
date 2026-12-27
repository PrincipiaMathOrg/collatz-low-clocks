set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2015.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2015, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2015 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2015.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2015

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 2015: u = 0 + 2015*2 = 4030, B = 2321362, arrivals 137/69. -/
theorem cell0_arrivals :
    iter 137 2321362 = 1 ∧ iter 69 20892257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2321362 ↔ P 20892257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2321362 = iter 136 20892257 := by
  decide +kernel
/-- Cell 1 at j = 2015: u = 1 + 2015*4 = 8061, B = 4643218, arrivals 70/70. -/
theorem cell1_arrivals :
    iter 70 4643218 = 1 ∧ iter 70 41788961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4643218 ↔ P 41788961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 73541. -/
theorem cell1_meet : iter 25 4643218 = iter 25 41788961 := by
  decide +kernel
/-- Cell 2 at j = 2015: u = 7 + 2015*8 = 16127, B = 9289234, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 9289234 = 1 ∧ iter 90 83603105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9289234 ↔ P 83603105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 1765496. -/
theorem cell2_meet : iter 23 9289234 = iter 23 83603105 := by
  decide +kernel
/-- Cell 3 at j = 2015: u = 11 + 2015*16 = 32251, B = 18576658, arrivals 64/110. -/
theorem cell3_arrivals :
    iter 64 18576658 = 1 ∧ iter 110 167189921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18576658 ↔ P 167189921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 109, value 2. -/
theorem cell3_meet : iter 109 18576658 = iter 109 167189921 := by
  decide +kernel
/-- Cell 4 at j = 2015: u = 19 + 2015*32 = 64499, B = 37151506, arrivals 65/111. -/
theorem cell4_arrivals :
    iter 65 37151506 = 1 ∧ iter 111 334363553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37151506 ↔ P 334363553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 37151506 = iter 110 334363553 := by
  decide +kernel
/-- Cell 5 at j = 2015: u = 3 + 2015*64 = 128963, B = 74282770, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 74282770 = 1 ∧ iter 142 668544929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74282770 ↔ P 668544929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 1452230. -/
theorem cell5_meet : iter 77 74282770 = iter 77 668544929 := by
  decide +kernel
/-- Cell 6 at j = 2015: u = 99 + 2015*128 = 258019, B = 148619026, arrivals 113/113. -/
theorem cell6_arrivals :
    iter 113 148619026 = 1 ∧ iter 113 1337571233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148619026 ↔ P 1337571233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 3138473. -/
theorem cell6_meet : iter 23 148619026 = iter 23 1337571233 := by
  decide +kernel
/-- Cell 7 at j = 2015: u = 35 + 2015*256 = 515875, B = 297144082, arrivals 114/114. -/
theorem cell7_arrivals :
    iter 114 297144082 = 1 ∧ iter 114 2674296737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297144082 ↔ P 2674296737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 66932912. -/
theorem cell7_meet : iter 18 297144082 = iter 18 2674296737 := by
  decide +kernel
/-- Cell 8 at j = 2015: u = 419 + 2015*512 = 1032099, B = 594489106, arrivals 96/115. -/
theorem cell8_arrivals :
    iter 96 594489106 = 1 ∧ iter 115 5350401953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594489106 ↔ P 5350401953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 594489106 ≠ iter k 5350401953 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2015: u = 675 + 2015*1024 = 2064035, B = 1188884242, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 1188884242 = 1 ∧ iter 173 10699958177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188884242 ↔ P 10699958177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 93, value 9578. -/
theorem cell9_meet : iter 93 1188884242 = iter 93 10699958177 := by
  decide +kernel
/-- Cell 10 at j = 2015: u = 163 + 2015*2048 = 4126883, B = 2377084690, arrivals 155/147. -/
theorem cell10_arrivals :
    iter 155 2377084690 = 1 ∧ iter 147 21393762209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2377084690 ↔ P 21393762209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 154, value 2. -/
theorem cell10_meet : iter 154 2377084690 = iter 154 21393762209 := by
  decide +kernel
/-- Cell 11 at j = 2015: u = 1187 + 2015*4096 = 8254627, B = 4754665234, arrivals 137/202. -/
theorem cell11_arrivals :
    iter 137 4754665234 = 1 ∧ iter 202 42791987105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4754665234 ↔ P 42791987105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4754665234 ≠ iter k 42791987105 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2015: u = 7331 + 2015*8192 = 16514211, B = 9512185618, arrivals 176/119. -/
theorem cell12_arrivals :
    iter 176 9512185618 = 1 ∧ iter 119 85609670561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9512185618 ↔ P 85609670561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9512185618 ≠ iter k 85609670561 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2015: u = 3235 + 2015*16384 = 33016995, B = 19017789202, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 19017789202 = 1 ∧ iter 169 171160102817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19017789202 ↔ P 171160102817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 99, value 64622. -/
theorem cell13_meet : iter 99 19017789202 = iter 99 171160102817 := by
  decide +kernel
/-- Cell 14 at j = 2015: u = 11427 + 2015*32768 = 66038947, B = 38038433554, arrivals 121/270. -/
theorem cell14_arrivals :
    iter 121 38038433554 = 1 ∧ iter 270 342345901985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38038433554 ↔ P 342345901985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38038433554 ≠ iter k 342345901985 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2015: u = 27811 + 2015*131072 = 264137891, B = 152143425298, arrivals 226/153. -/
theorem cell16_arrivals :
    iter 226 152143425298 = 1 ∧ iter 153 1369290827681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152143425298 ↔ P 1369290827681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 152143425298 ≠ iter k 1369290827681 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2015: u = 224419 + 2015*262144 = 528444579, B = 304384077586, arrivals 181/265. -/
theorem cell17_arrivals :
    iter 181 304384077586 = 1 ∧ iter 265 2739456698273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304384077586 ↔ P 2739456698273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 264, value 2. -/
theorem cell17_meet : iter 264 304384077586 = iter 264 2739456698273 := by
  decide +kernel
/-- Cell 18 at j = 2015: u = 93347 + 2015*524288 = 1056533667, B = 608563392274, arrivals 87/293. -/
theorem cell18_arrivals :
    iter 87 608563392274 = 1 ∧ iter 293 5477070530465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608563392274 ↔ P 5477070530465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 292, value 2. -/
theorem cell18_meet : iter 292 608563392274 = iter 292 5477070530465 := by
  decide +kernel
/-- Cell 28 at j = 2015: u = 409824419 + 2015*452984832 = 913174260899, B = 525988374277906, arrivals 233/382. -/
theorem cell28_arrivals :
    iter 233 525988374277906 = 1 ∧ iter 382 4733895368501153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525988374277906 ↔ P 4733895368501153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 525988374277906 ≠ iter k 4733895368501153 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2015: [8, 11, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 594489106 ≠ iter k 5350401953 ∧
    iter k 4754665234 ≠ iter k 42791987105 ∧
    iter k 9512185618 ≠ iter k 85609670561 ∧
    iter k 38038433554 ≠ iter k 342345901985 ∧
    iter k 152143425298 ≠ iter k 1369290827681 ∧
    iter k 525988374277906 ≠ iter k 4733895368501153 :=
  ⟨cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2015
