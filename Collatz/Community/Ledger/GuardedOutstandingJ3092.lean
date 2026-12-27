set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3092.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3092, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3092 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3092.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3092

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










/-- Cell 0 at j = 3092: u = 0 + 3092*2 = 6184, B = 3562066, arrivals 98/98. -/
theorem cell0_arrivals :
    iter 98 3562066 = 1 ∧ iter 98 32058593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3562066 ↔ P 32058593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 911. -/
theorem cell0_meet : iter 69 3562066 = iter 69 32058593 := by
  decide +kernel
/-- Cell 1 at j = 3092: u = 1 + 3092*4 = 12369, B = 7124626, arrivals 50/99. -/
theorem cell1_arrivals :
    iter 50 7124626 = 1 ∧ iter 99 64121633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7124626 ↔ P 64121633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7124626 ≠ iter k 64121633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3092: u = 7 + 3092*8 = 24743, B = 14252050, arrivals 200/181. -/
theorem cell2_arrivals :
    iter 200 14252050 = 1 ∧ iter 181 128268449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14252050 ↔ P 128268449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14252050 ≠ iter k 128268449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3092: u = 11 + 3092*16 = 49483, B = 28502290, arrivals 71/71. -/
theorem cell3_arrivals :
    iter 71 28502290 = 1 ∧ iter 71 256520609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28502290 ↔ P 256520609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 2285336. -/
theorem cell3_meet : iter 29 28502290 = iter 29 256520609 := by
  decide +kernel
/-- Cell 4 at j = 3092: u = 19 + 3092*32 = 98963, B = 57002770, arrivals 91/110. -/
theorem cell4_arrivals :
    iter 91 57002770 = 1 ∧ iter 110 513024929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57002770 ↔ P 513024929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57002770 ≠ iter k 513024929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3092: u = 3 + 3092*64 = 197891, B = 113985298, arrivals 271/119. -/
theorem cell5_arrivals :
    iter 271 113985298 = 1 ∧ iter 119 1025867681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113985298 ↔ P 1025867681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 270, value 2. -/
theorem cell5_meet : iter 270 113985298 = iter 270 1025867681 := by
  decide +kernel
/-- Cell 6 at j = 3092: u = 99 + 3092*128 = 395875, B = 228024082, arrivals 74/196. -/
theorem cell6_arrivals :
    iter 74 228024082 = 1 ∧ iter 196 2052216737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228024082 ↔ P 2052216737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 228024082 = iter 195 2052216737 := by
  decide +kernel
/-- Cell 7 at j = 3092: u = 35 + 3092*256 = 791587, B = 455954194, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 455954194 = 1 ∧ iter 105 4103587745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455954194 ↔ P 4103587745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 45646904. -/
theorem cell7_meet : iter 16 455954194 = iter 16 4103587745 := by
  decide +kernel
/-- Cell 8 at j = 3092: u = 419 + 3092*512 = 1583523, B = 912109330, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 912109330 = 1 ∧ iter 90 8208983969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912109330 ↔ P 8208983969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 50, value 76268. -/
theorem cell8_meet : iter 50 912109330 = iter 50 8208983969 := by
  decide +kernel
/-- Cell 9 at j = 3092: u = 675 + 3092*1024 = 3166883, B = 1824124690, arrivals 91/96. -/
theorem cell9_arrivals :
    iter 91 1824124690 = 1 ∧ iter 96 16417122209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1824124690 ↔ P 16417122209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1824124690 ≠ iter k 16417122209 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3092: u = 163 + 3092*2048 = 6332579, B = 3647565586, arrivals 200/208. -/
theorem cell10_arrivals :
    iter 200 3647565586 = 1 ∧ iter 208 32828090273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3647565586 ↔ P 32828090273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3647565586 = iter 207 32828090273 := by
  decide +kernel
/-- Cell 11 at j = 3092: u = 1187 + 3092*4096 = 12666019, B = 7295627026, arrivals 182/155. -/
theorem cell11_arrivals :
    iter 182 7295627026 = 1 ∧ iter 155 65660643233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7295627026 ↔ P 65660643233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7295627026 ≠ iter k 65660643233 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3092: u = 7331 + 3092*8192 = 25336995, B = 14594109202, arrivals 194/194. -/
theorem cell12_arrivals :
    iter 194 14594109202 = 1 ∧ iter 194 131346982817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14594109202 ↔ P 131346982817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 5033. -/
theorem cell12_meet : iter 134 14594109202 = iter 134 131346982817 := by
  decide +kernel
/-- Cell 13 at j = 3092: u = 3235 + 3092*16384 = 50662563, B = 29181636370, arrivals 203/287. -/
theorem cell13_arrivals :
    iter 203 29181636370 = 1 ∧ iter 287 262634727329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29181636370 ↔ P 262634727329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 286, value 2. -/
theorem cell13_meet : iter 286 29181636370 = iter 286 262634727329 := by
  decide +kernel
/-- Cell 14 at j = 3092: u = 11427 + 3092*32768 = 101330083, B = 58366127890, arrivals 96/204. -/
theorem cell14_arrivals :
    iter 96 58366127890 = 1 ∧ iter 204 525295151009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58366127890 ↔ P 525295151009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 58366127890 = iter 203 525295151009 := by
  decide +kernel
/-- Cell 16 at j = 3092: u = 27811 + 3092*131072 = 405302435, B = 233454202642, arrivals 233/198. -/
theorem cell16_arrivals :
    iter 233 233454202642 = 1 ∧ iter 198 2101087823777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233454202642 ↔ P 2101087823777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 233454202642 ≠ iter k 2101087823777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3092: u = 224419 + 3092*262144 = 810773667, B = 467005632274, arrivals 253/253. -/
theorem cell17_arrivals :
    iter 253 467005632274 = 1 ∧ iter 253 4203050690465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467005632274 ↔ P 4203050690465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 225, value 1262. -/
theorem cell17_meet : iter 225 467005632274 = iter 225 4203050690465 := by
  decide +kernel
/-- Cell 18 at j = 3092: u = 93347 + 3092*524288 = 1621191843, B = 933806501650, arrivals 189/208. -/
theorem cell18_arrivals :
    iter 189 933806501650 = 1 ∧ iter 208 8404258514849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933806501650 ↔ P 8404258514849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 933806501650 ≠ iter k 8404258514849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3092: u = 409824419 + 3092*452984832 = 1401038924963, B = 806998420778770, arrivals 259/213. -/
theorem cell28_arrivals :
    iter 259 806998420778770 = 1 ∧ iter 213 7262985787008929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806998420778770 ↔ P 7262985787008929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 806998420778770 = iter 258 7262985787008929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3092: [1, 2, 4, 9, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7124626 ≠ iter k 64121633 ∧
    iter k 14252050 ≠ iter k 128268449 ∧
    iter k 57002770 ≠ iter k 513024929 ∧
    iter k 1824124690 ≠ iter k 16417122209 ∧
    iter k 7295627026 ≠ iter k 65660643233 ∧
    iter k 233454202642 ≠ iter k 2101087823777 ∧
    iter k 933806501650 ≠ iter k 8404258514849 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3092
