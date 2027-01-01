set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1278.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1278, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1278 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1278.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1278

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










/-- Cell 0 at j = 1278: u = 0 + 1278*2 = 2556, B = 1472338, arrivals 100/65. -/
theorem cell0_arrivals :
    iter 100 1472338 = 1 ∧ iter 65 13251041 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1472338 ↔ P 13251041 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1472338 ≠ iter k 13251041 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1278: u = 1 + 1278*4 = 5113, B = 2945170, arrivals 128/101. -/
theorem cell1_arrivals :
    iter 128 2945170 = 1 ∧ iter 101 26506529 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2945170 ↔ P 26506529 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2945170 ≠ iter k 26506529 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1278: u = 7 + 1278*8 = 10231, B = 5893138, arrivals 56/186. -/
theorem cell2_arrivals :
    iter 56 5893138 = 1 ∧ iter 186 53038241 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5893138 ↔ P 53038241 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 185, value 2. -/
theorem cell2_meet : iter 185 5893138 = iter 185 53038241 := by
  decide +kernel
/-- Cell 3 at j = 1278: u = 11 + 1278*16 = 20459, B = 11784466, arrivals 187/160. -/
theorem cell3_arrivals :
    iter 187 11784466 = 1 ∧ iter 160 106060193 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11784466 ↔ P 106060193 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11784466 ≠ iter k 106060193 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1278: u = 19 + 1278*32 = 40915, B = 23567122, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 23567122 = 1 ∧ iter 85 212104097 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23567122 ↔ P 212104097 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 58, value 209. -/
theorem cell4_meet : iter 58 23567122 = iter 58 212104097 := by
  decide +kernel
/-- Cell 5 at j = 1278: u = 3 + 1278*64 = 81795, B = 47114002, arrivals 143/151. -/
theorem cell5_arrivals :
    iter 143 47114002 = 1 ∧ iter 151 424026017 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47114002 ↔ P 424026017 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 47114002 = iter 150 424026017 := by
  decide +kernel
/-- Cell 6 at j = 1278: u = 99 + 1278*128 = 163683, B = 94281490, arrivals 87/133. -/
theorem cell6_arrivals :
    iter 87 94281490 = 1 ∧ iter 133 848533409 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94281490 ↔ P 848533409 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 94281490 = iter 132 848533409 := by
  decide +kernel
/-- Cell 7 at j = 1278: u = 35 + 1278*256 = 327203, B = 188469010, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 188469010 = 1 ∧ iter 134 1696221089 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188469010 ↔ P 1696221089 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 344. -/
theorem cell7_meet : iter 111 188469010 = iter 111 1696221089 := by
  decide +kernel
/-- Cell 8 at j = 1278: u = 419 + 1278*512 = 654755, B = 377138962, arrivals 89/89. -/
theorem cell8_arrivals :
    iter 89 377138962 = 1 ∧ iter 89 3394250657 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377138962 ↔ P 3394250657 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 42476042. -/
theorem cell8_meet : iter 19 377138962 = iter 19 3394250657 := by
  decide +kernel
/-- Cell 9 at j = 1278: u = 675 + 1278*1024 = 1309347, B = 754183954, arrivals 269/204. -/
theorem cell9_arrivals :
    iter 269 754183954 = 1 ∧ iter 204 6787655585 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754183954 ↔ P 6787655585 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 754183954 ≠ iter k 6787655585 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1278: u = 163 + 1278*2048 = 2617507, B = 1507684114, arrivals 110/167. -/
theorem cell10_arrivals :
    iter 110 1507684114 = 1 ∧ iter 167 13569157025 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1507684114 ↔ P 13569157025 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1507684114 ≠ iter k 13569157025 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1278: u = 1187 + 1278*4096 = 5235875, B = 3015864082, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 3015864082 = 1 ∧ iter 138 27142776737 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3015864082 ↔ P 27142776737 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 89, value 43193. -/
theorem cell11_meet : iter 89 3015864082 = iter 89 27142776737 := by
  decide +kernel
/-- Cell 12 at j = 1278: u = 7331 + 1278*8192 = 10476707, B = 6034583314, arrivals 191/131. -/
theorem cell12_arrivals :
    iter 191 6034583314 = 1 ∧ iter 131 54311249825 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6034583314 ↔ P 54311249825 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 6034583314 = iter 190 54311249825 := by
  decide +kernel
/-- Cell 13 at j = 1278: u = 3235 + 1278*16384 = 20941987, B = 12062584594, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 12062584594 = 1 ∧ iter 197 108563261345 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12062584594 ↔ P 108563261345 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 84, value 149232098. -/
theorem cell13_meet : iter 84 12062584594 = iter 84 108563261345 := by
  decide +kernel
/-- Cell 14 at j = 1278: u = 11427 + 1278*32768 = 41888931, B = 24128024338, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 24128024338 = 1 ∧ iter 141 217152219041 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24128024338 ↔ P 217152219041 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 35948. -/
theorem cell14_meet : iter 78 24128024338 = iter 78 217152219041 := by
  decide +kernel
/-- Cell 16 at j = 1278: u = 27811 + 1278*131072 = 167537827, B = 96501788434, arrivals 135/173. -/
theorem cell16_arrivals :
    iter 135 96501788434 = 1 ∧ iter 173 868516095905 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96501788434 ↔ P 868516095905 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 96501788434 = iter 172 868516095905 := by
  decide +kernel
/-- Cell 17 at j = 1278: u = 224419 + 1278*262144 = 335244451, B = 193100803858, arrivals 117/220. -/
theorem cell17_arrivals :
    iter 117 193100803858 = 1 ∧ iter 220 1737907234721 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193100803858 ↔ P 1737907234721 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 193100803858 ≠ iter k 1737907234721 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1278: u = 93347 + 1278*524288 = 670133411, B = 385996844818, arrivals 145/164. -/
theorem cell18_arrivals :
    iter 145 385996844818 = 1 ∧ iter 164 3473971603361 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385996844818 ↔ P 3473971603361 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 385996844818 ≠ iter k 3473971603361 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1278: u = 409824419 + 1278*452984832 = 579324439715, B = 333690877275922, arrivals 202/153. -/
theorem cell28_arrivals :
    iter 202 333690877275922 = 1 ∧ iter 153 3003217895483297 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333690877275922 ↔ P 3003217895483297 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 333690877275922 ≠ iter k 3003217895483297 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1278: [0, 1, 3, 9, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1472338 ≠ iter k 13251041 ∧
    iter k 2945170 ≠ iter k 26506529 ∧
    iter k 11784466 ≠ iter k 106060193 ∧
    iter k 754183954 ≠ iter k 6787655585 ∧
    iter k 1507684114 ≠ iter k 13569157025 ∧
    iter k 193100803858 ≠ iter k 1737907234721 ∧
    iter k 385996844818 ≠ iter k 3473971603361 ∧
    iter k 333690877275922 ≠ iter k 3003217895483297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1278
