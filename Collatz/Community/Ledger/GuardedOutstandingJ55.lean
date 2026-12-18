set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 55.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 55, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 55 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 55.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ55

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










/-- Cell 0 at j = 55: u = 0 + 55*2 = 110, B = 63442, arrivals 86/108. -/
theorem cell0_arrivals :
    iter 86 63442 = 1 ∧ iter 108 570977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63442 ↔ P 570977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 63442 = iter 107 570977 := by
  decide +kernel
/-- Cell 1 at j = 55: u = 1 + 55*4 = 221, B = 127378, arrivals 68/144. -/
theorem cell1_arrivals :
    iter 68 127378 = 1 ∧ iter 144 1146401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127378 ↔ P 1146401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 127378 = iter 143 1146401 := by
  decide +kernel
/-- Cell 2 at j = 55: u = 7 + 55*8 = 447, B = 257554, arrivals 126/37. -/
theorem cell2_arrivals :
    iter 126 257554 = 1 ∧ iter 37 2317985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257554 ↔ P 2317985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 257554 ≠ iter k 2317985 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 55: u = 11 + 55*16 = 891, B = 513298, arrivals 100/89. -/
theorem cell3_arrivals :
    iter 100 513298 = 1 ∧ iter 89 4619681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513298 ↔ P 4619681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 513298 ≠ iter k 4619681 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 55: u = 19 + 55*32 = 1779, B = 1024786, arrivals 147/147. -/
theorem cell4_arrivals :
    iter 147 1024786 = 1 ∧ iter 147 9223073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1024786 ↔ P 9223073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 24347. -/
theorem cell4_meet : iter 26 1024786 = iter 26 9223073 := by
  decide +kernel
/-- Cell 5 at j = 55: u = 3 + 55*64 = 3523, B = 2029330, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 2029330 = 1 ∧ iter 148 18263969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2029330 ↔ P 18263969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 47. -/
theorem cell5_meet : iter 82 2029330 = iter 82 18263969 := by
  decide +kernel
/-- Cell 6 at j = 55: u = 99 + 55*128 = 7139, B = 4112146, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 4112146 = 1 ∧ iter 95 37009313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4112146 ↔ P 37009313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 3530. -/
theorem cell6_meet : iter 72 4112146 = iter 72 37009313 := by
  decide +kernel
/-- Cell 7 at j = 55: u = 35 + 55*256 = 14115, B = 8130322, arrivals 150/177. -/
theorem cell7_arrivals :
    iter 150 8130322 = 1 ∧ iter 177 73172897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8130322 ↔ P 73172897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 8130322 ≠ iter k 73172897 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 55: u = 419 + 55*512 = 28579, B = 16461586, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 16461586 = 1 ∧ iter 132 148154273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16461586 ↔ P 148154273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 521444. -/
theorem cell8_meet : iter 24 16461586 = iter 24 148154273 := by
  decide +kernel
/-- Cell 9 at j = 55: u = 675 + 55*1024 = 56995, B = 32829202, arrivals 60/60. -/
theorem cell9_arrivals :
    iter 60 32829202 = 1 ∧ iter 60 295462817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32829202 ↔ P 295462817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 346637. -/
theorem cell9_meet : iter 24 32829202 = iter 24 295462817 := by
  decide +kernel
/-- Cell 10 at j = 55: u = 163 + 55*2048 = 112803, B = 64974610, arrivals 80/118. -/
theorem cell10_arrivals :
    iter 80 64974610 = 1 ∧ iter 118 584771489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64974610 ↔ P 584771489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 117, value 2. -/
theorem cell10_meet : iter 117 64974610 = iter 117 584771489 := by
  decide +kernel
/-- Cell 11 at j = 55: u = 1187 + 55*4096 = 226467, B = 130445074, arrivals 154/200. -/
theorem cell11_arrivals :
    iter 154 130445074 = 1 ∧ iter 200 1174005665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130445074 ↔ P 1174005665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 199, value 2. -/
theorem cell11_meet : iter 199 130445074 = iter 199 1174005665 := by
  decide +kernel
/-- Cell 12 at j = 55: u = 7331 + 55*8192 = 457891, B = 263745298, arrivals 144/147. -/
theorem cell12_arrivals :
    iter 144 263745298 = 1 ∧ iter 147 2373707681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263745298 ↔ P 2373707681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 263745298 ≠ iter k 2373707681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 55: u = 3235 + 55*16384 = 904355, B = 520908562, arrivals 137/99. -/
theorem cell13_arrivals :
    iter 137 520908562 = 1 ∧ iter 99 4688177057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520908562 ↔ P 4688177057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 136, value 2. -/
theorem cell13_meet : iter 136 520908562 = iter 136 4688177057 := by
  decide +kernel
/-- Cell 14 at j = 55: u = 11427 + 55*32768 = 1813667, B = 1044672274, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 1044672274 = 1 ∧ iter 138 9402050465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044672274 ↔ P 9402050465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 70, value 44273. -/
theorem cell14_meet : iter 70 1044672274 = iter 70 9402050465 := by
  decide +kernel
/-- Cell 16 at j = 55: u = 27811 + 55*131072 = 7236771, B = 4168380178, arrivals 178/121. -/
theorem cell16_arrivals :
    iter 178 4168380178 = 1 ∧ iter 121 37515421601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4168380178 ↔ P 37515421601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 4168380178 ≠ iter k 37515421601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 55: u = 224419 + 55*262144 = 14642339, B = 8433987346, arrivals 179/168. -/
theorem cell17_arrivals :
    iter 179 8433987346 = 1 ∧ iter 168 75905886113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8433987346 ↔ P 75905886113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 8433987346 ≠ iter k 75905886113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 55: u = 93347 + 55*524288 = 28929187, B = 16663211794, arrivals 96/226. -/
theorem cell18_arrivals :
    iter 96 16663211794 = 1 ∧ iter 226 149968906145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16663211794 ↔ P 149968906145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 2. -/
theorem cell18_meet : iter 225 16663211794 = iter 225 149968906145 := by
  decide +kernel
/-- Cell 28 at j = 55: u = 409824419 + 55*452984832 = 25323990179, B = 14586618343186, arrivals 158/158. -/
theorem cell28_arrivals :
    iter 158 14586618343186 = 1 ∧ iter 158 131279565088673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14586618343186 ↔ P 131279565088673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 2569847681. -/
theorem cell28_meet : iter 41 14586618343186 = iter 41 131279565088673 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 55: [2, 3, 7, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 257554 ≠ iter k 2317985 ∧
    iter k 513298 ≠ iter k 4619681 ∧
    iter k 8130322 ≠ iter k 73172897 ∧
    iter k 263745298 ≠ iter k 2373707681 ∧
    iter k 4168380178 ≠ iter k 37515421601 ∧
    iter k 8433987346 ≠ iter k 75905886113 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ55
