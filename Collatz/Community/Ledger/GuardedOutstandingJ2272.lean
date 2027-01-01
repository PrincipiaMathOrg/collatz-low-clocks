set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2272.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2272, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2272 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2272.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2272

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










/-- Cell 0 at j = 2272: u = 0 + 2272*2 = 4544, B = 2617426, arrivals 66/207. -/
theorem cell0_arrivals :
    iter 66 2617426 = 1 ∧ iter 207 23556833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2617426 ↔ P 23556833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2617426 ≠ iter k 23556833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2272: u = 1 + 2272*4 = 9089, B = 5235346, arrivals 132/70. -/
theorem cell1_arrivals :
    iter 132 5235346 = 1 ∧ iter 70 47118113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5235346 ↔ P 47118113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5235346 = iter 131 47118113 := by
  decide +kernel
/-- Cell 2 at j = 2272: u = 7 + 2272*8 = 18183, B = 10473490, arrivals 125/190. -/
theorem cell2_arrivals :
    iter 125 10473490 = 1 ∧ iter 190 94261409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10473490 ↔ P 94261409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10473490 ≠ iter k 94261409 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2272: u = 11 + 2272*16 = 36363, B = 20945170, arrivals 134/69. -/
theorem cell3_arrivals :
    iter 134 20945170 = 1 ∧ iter 69 188506529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20945170 ↔ P 188506529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 20945170 ≠ iter k 188506529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2272: u = 19 + 2272*32 = 72723, B = 41888530, arrivals 192/192. -/
theorem cell4_arrivals :
    iter 192 41888530 = 1 ∧ iter 192 376996769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41888530 ↔ P 376996769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 20. -/
theorem cell4_meet : iter 186 41888530 = iter 186 376996769 := by
  decide +kernel
/-- Cell 5 at j = 2272: u = 3 + 2272*64 = 145411, B = 83756818, arrivals 109/74. -/
theorem cell5_arrivals :
    iter 109 83756818 = 1 ∧ iter 74 753811361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83756818 ↔ P 753811361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 83756818 ≠ iter k 753811361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2272: u = 99 + 2272*128 = 290915, B = 167567122, arrivals 129/189. -/
theorem cell6_arrivals :
    iter 129 167567122 = 1 ∧ iter 189 1508104097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167567122 ↔ P 1508104097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 167567122 = iter 188 1508104097 := by
  decide +kernel
/-- Cell 7 at j = 2272: u = 35 + 2272*256 = 581667, B = 335040274, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 335040274 = 1 ∧ iter 195 3015362465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335040274 ↔ P 3015362465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33541859. -/
theorem cell7_meet : iter 16 335040274 = iter 16 3015362465 := by
  decide +kernel
/-- Cell 8 at j = 2272: u = 419 + 2272*512 = 1163683, B = 670281490, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 670281490 = 1 ∧ iter 112 6032533409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670281490 ↔ P 6032533409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 50327876. -/
theorem cell8_meet : iter 18 670281490 = iter 18 6032533409 := by
  decide +kernel
/-- Cell 9 at j = 2272: u = 675 + 2272*1024 = 2327203, B = 1340469010, arrivals 170/197. -/
theorem cell9_arrivals :
    iter 170 1340469010 = 1 ∧ iter 197 12064221089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1340469010 ↔ P 12064221089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1340469010 ≠ iter k 12064221089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2272: u = 163 + 2272*2048 = 4653219, B = 2680254226, arrivals 76/171. -/
theorem cell10_arrivals :
    iter 76 2680254226 = 1 ∧ iter 171 24122288033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2680254226 ↔ P 24122288033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2680254226 ≠ iter k 24122288033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2272: u = 1187 + 2272*4096 = 9307299, B = 5361004306, arrivals 142/283. -/
theorem cell11_arrivals :
    iter 142 5361004306 = 1 ∧ iter 283 48249038753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5361004306 ↔ P 48249038753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5361004306 ≠ iter k 48249038753 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2272: u = 7331 + 2272*8192 = 18619555, B = 10724863762, arrivals 135/116. -/
theorem cell12_arrivals :
    iter 135 10724863762 = 1 ∧ iter 116 96523773857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10724863762 ↔ P 96523773857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10724863762 ≠ iter k 96523773857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2272: u = 3235 + 2272*16384 = 37227683, B = 21443145490, arrivals 201/163. -/
theorem cell13_arrivals :
    iter 201 21443145490 = 1 ∧ iter 163 192988309409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21443145490 ↔ P 192988309409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21443145490 = iter 200 192988309409 := by
  decide +kernel
/-- Cell 14 at j = 2272: u = 11427 + 2272*32768 = 74460323, B = 42889146130, arrivals 183/137. -/
theorem cell14_arrivals :
    iter 183 42889146130 = 1 ∧ iter 137 386002315169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42889146130 ↔ P 386002315169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 182, value 2. -/
theorem cell14_meet : iter 182 42889146130 = iter 182 386002315169 := by
  decide +kernel
/-- Cell 16 at j = 2272: u = 27811 + 2272*131072 = 297823395, B = 171546275602, arrivals 204/204. -/
theorem cell16_arrivals :
    iter 204 171546275602 = 1 ∧ iter 204 1543916480417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171546275602 ↔ P 1543916480417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 310180313. -/
theorem cell16_meet : iter 63 171546275602 = iter 63 1543916480417 := by
  decide +kernel
/-- Cell 17 at j = 2272: u = 224419 + 2272*262144 = 595815587, B = 343189778194, arrivals 140/178. -/
theorem cell17_arrivals :
    iter 140 343189778194 = 1 ∧ iter 178 3088708003745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343189778194 ↔ P 3088708003745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 343189778194 = iter 177 3088708003745 := by
  decide +kernel
/-- Cell 18 at j = 2272: u = 93347 + 2272*524288 = 1191275683, B = 686174793490, arrivals 206/206. -/
theorem cell18_arrivals :
    iter 206 686174793490 = 1 ∧ iter 206 6175573141409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 686174793490 ↔ P 6175573141409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 229500602. -/
theorem cell18_meet : iter 48 686174793490 = iter 48 6175573141409 := by
  decide +kernel
/-- Cell 28 at j = 2272: u = 409824419 + 2272*452984832 = 1029591362723, B = 593044624928530, arrivals 211/206. -/
theorem cell28_arrivals :
    iter 211 593044624928530 = 1 ∧ iter 206 5337401624356769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593044624928530 ↔ P 5337401624356769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 593044624928530 ≠ iter k 5337401624356769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2272: [0, 2, 3, 5, 9, 10, 11, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2617426 ≠ iter k 23556833 ∧
    iter k 10473490 ≠ iter k 94261409 ∧
    iter k 20945170 ≠ iter k 188506529 ∧
    iter k 83756818 ≠ iter k 753811361 ∧
    iter k 1340469010 ≠ iter k 12064221089 ∧
    iter k 2680254226 ≠ iter k 24122288033 ∧
    iter k 5361004306 ≠ iter k 48249038753 ∧
    iter k 10724863762 ≠ iter k 96523773857 ∧
    iter k 593044624928530 ≠ iter k 5337401624356769 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2272
