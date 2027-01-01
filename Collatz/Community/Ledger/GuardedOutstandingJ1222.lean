set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1222.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1222, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1222 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1222.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1222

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










/-- Cell 0 at j = 1222: u = 0 + 1222*2 = 2444, B = 1407826, arrivals 119/73. -/
theorem cell0_arrivals :
    iter 119 1407826 = 1 ∧ iter 73 12670433 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1407826 ↔ P 12670433 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 118, value 2. -/
theorem cell0_meet : iter 118 1407826 = iter 118 12670433 := by
  decide +kernel
/-- Cell 1 at j = 1222: u = 1 + 1222*4 = 4889, B = 2816146, arrivals 74/104. -/
theorem cell1_arrivals :
    iter 74 2816146 = 1 ∧ iter 104 25345313 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2816146 ↔ P 25345313 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 2816146 = iter 103 25345313 := by
  decide +kernel
/-- Cell 2 at j = 1222: u = 7 + 1222*8 = 9783, B = 5635090, arrivals 132/121. -/
theorem cell2_arrivals :
    iter 132 5635090 = 1 ∧ iter 121 50715809 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5635090 ↔ P 50715809 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5635090 ≠ iter k 50715809 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1222: u = 11 + 1222*16 = 19563, B = 11268370, arrivals 160/160. -/
theorem cell3_arrivals :
    iter 160 11268370 = 1 ∧ iter 160 101415329 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11268370 ↔ P 101415329 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 72, value 87032. -/
theorem cell3_meet : iter 72 11268370 = iter 72 101415329 := by
  decide +kernel
/-- Cell 4 at j = 1222: u = 19 + 1222*32 = 39123, B = 22534930, arrivals 134/134. -/
theorem cell4_arrivals :
    iter 134 22534930 = 1 ∧ iter 134 202814369 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22534930 ↔ P 202814369 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 398. -/
theorem cell4_meet : iter 57 22534930 = iter 57 202814369 := by
  decide +kernel
/-- Cell 5 at j = 1222: u = 3 + 1222*64 = 78211, B = 45049618, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 45049618 = 1 ∧ iter 108 405446561 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45049618 ↔ P 405446561 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 49, value 7535. -/
theorem cell5_meet : iter 49 45049618 = iter 49 405446561 := by
  decide +kernel
/-- Cell 6 at j = 1222: u = 99 + 1222*128 = 156515, B = 90152722, arrivals 136/163. -/
theorem cell6_arrivals :
    iter 136 90152722 = 1 ∧ iter 163 811374497 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90152722 ↔ P 811374497 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 90152722 ≠ iter k 811374497 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1222: u = 35 + 1222*256 = 312867, B = 180211474, arrivals 164/80. -/
theorem cell7_arrivals :
    iter 164 180211474 = 1 ∧ iter 80 1621903265 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180211474 ↔ P 1621903265 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 180211474 = iter 163 1621903265 := by
  decide +kernel
/-- Cell 8 at j = 1222: u = 419 + 1222*512 = 626083, B = 360623890, arrivals 149/65. -/
theorem cell8_arrivals :
    iter 149 360623890 = 1 ∧ iter 65 3245615009 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360623890 ↔ P 3245615009 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 148, value 2. -/
theorem cell8_meet : iter 148 360623890 = iter 148 3245615009 := by
  decide +kernel
/-- Cell 9 at j = 1222: u = 675 + 1222*1024 = 1252003, B = 721153810, arrivals 112/128. -/
theorem cell9_arrivals :
    iter 112 721153810 = 1 ∧ iter 128 6490384289 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721153810 ↔ P 6490384289 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 721153810 = iter 127 6490384289 := by
  decide +kernel
/-- Cell 10 at j = 1222: u = 163 + 1222*2048 = 2502819, B = 1441623826, arrivals 83/224. -/
theorem cell10_arrivals :
    iter 83 1441623826 = 1 ∧ iter 224 12974614433 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1441623826 ↔ P 12974614433 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1441623826 ≠ iter k 12974614433 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1222: u = 1187 + 1222*4096 = 5006499, B = 2883743506, arrivals 98/98. -/
theorem cell11_arrivals :
    iter 98 2883743506 = 1 ∧ iter 98 25953691553 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2883743506 ↔ P 25953691553 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 610355. -/
theorem cell11_meet : iter 55 2883743506 = iter 55 25953691553 := by
  decide +kernel
/-- Cell 12 at j = 1222: u = 7331 + 1222*8192 = 10017955, B = 5770342162, arrivals 123/153. -/
theorem cell12_arrivals :
    iter 123 5770342162 = 1 ∧ iter 153 51933079457 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5770342162 ↔ P 51933079457 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 152, value 2. -/
theorem cell12_meet : iter 152 5770342162 = iter 152 51933079457 := by
  decide +kernel
/-- Cell 13 at j = 1222: u = 3235 + 1222*16384 = 20024483, B = 11534102290, arrivals 132/132. -/
theorem cell13_arrivals :
    iter 132 11534102290 = 1 ∧ iter 132 103806920609 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11534102290 ↔ P 103806920609 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 6509936. -/
theorem cell13_meet : iter 52 11534102290 = iter 52 103806920609 := by
  decide +kernel
/-- Cell 14 at j = 1222: u = 11427 + 1222*32768 = 40053923, B = 23071059730, arrivals 171/228. -/
theorem cell14_arrivals :
    iter 171 23071059730 = 1 ∧ iter 228 207639537569 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23071059730 ↔ P 207639537569 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23071059730 ≠ iter k 207639537569 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1222: u = 27811 + 1222*131072 = 160197795, B = 92273930002, arrivals 154/173. -/
theorem cell16_arrivals :
    iter 154 92273930002 = 1 ∧ iter 173 830465370017 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92273930002 ↔ P 830465370017 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 92273930002 ≠ iter k 830465370017 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1222: u = 224419 + 1222*262144 = 320564387, B = 184645086994, arrivals 136/193. -/
theorem cell17_arrivals :
    iter 136 184645086994 = 1 ∧ iter 193 1661805782945 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184645086994 ↔ P 1661805782945 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 184645086994 ≠ iter k 1661805782945 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1222: u = 93347 + 1222*524288 = 640773283, B = 369085411090, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 369085411090 = 1 ∧ iter 194 3321768699809 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369085411090 ↔ P 3321768699809 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 173990. -/
theorem cell18_meet : iter 86 369085411090 = iter 86 3321768699809 := by
  decide +kernel
/-- Cell 28 at j = 1222: u = 409824419 + 1222*452984832 = 553957289123, B = 319079398534930, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 319079398534930 = 1 ∧ iter 264 2871714586814369 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319079398534930 ↔ P 2871714586814369 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 1780683311. -/
theorem cell28_meet : iter 65 319079398534930 = iter 65 2871714586814369 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1222: [2, 6, 10, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5635090 ≠ iter k 50715809 ∧
    iter k 90152722 ≠ iter k 811374497 ∧
    iter k 1441623826 ≠ iter k 12974614433 ∧
    iter k 23071059730 ≠ iter k 207639537569 ∧
    iter k 92273930002 ≠ iter k 830465370017 ∧
    iter k 184645086994 ≠ iter k 1661805782945 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1222
