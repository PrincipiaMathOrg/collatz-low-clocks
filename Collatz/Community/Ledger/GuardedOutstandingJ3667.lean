set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3667.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3667, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3667 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3667.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3667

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










/-- Cell 0 at j = 3667: u = 0 + 3667*2 = 7334, B = 4224466, arrivals 130/73. -/
theorem cell0_arrivals :
    iter 130 4224466 = 1 ∧ iter 73 38020193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4224466 ↔ P 38020193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4224466 ≠ iter k 38020193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3667: u = 1 + 3667*4 = 14669, B = 8449426, arrivals 74/104. -/
theorem cell1_arrivals :
    iter 74 8449426 = 1 ∧ iter 104 76044833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8449426 ↔ P 76044833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 8449426 = iter 103 76044833 := by
  decide +kernel
/-- Cell 2 at j = 3667: u = 7 + 3667*8 = 29343, B = 16901650, arrivals 113/89. -/
theorem cell2_arrivals :
    iter 113 16901650 = 1 ∧ iter 89 152114849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16901650 ↔ P 152114849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 16901650 = iter 112 152114849 := by
  decide +kernel
/-- Cell 3 at j = 3667: u = 11 + 3667*16 = 58683, B = 33801490, arrivals 133/90. -/
theorem cell3_arrivals :
    iter 133 33801490 = 1 ∧ iter 90 304213409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33801490 ↔ P 304213409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33801490 ≠ iter k 304213409 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3667: u = 19 + 3667*32 = 117363, B = 67601170, arrivals 107/188. -/
theorem cell4_arrivals :
    iter 107 67601170 = 1 ∧ iter 188 608410529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67601170 ↔ P 608410529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67601170 ≠ iter k 608410529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3667: u = 3 + 3667*64 = 234691, B = 135182098, arrivals 108/154. -/
theorem cell5_arrivals :
    iter 108 135182098 = 1 ∧ iter 154 1216638881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135182098 ↔ P 1216638881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 135182098 = iter 153 1216638881 := by
  decide +kernel
/-- Cell 6 at j = 3667: u = 99 + 3667*128 = 469475, B = 270417682, arrivals 182/136. -/
theorem cell6_arrivals :
    iter 182 270417682 = 1 ∧ iter 136 2433759137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270417682 ↔ P 2433759137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 270417682 = iter 181 2433759137 := by
  decide +kernel
/-- Cell 7 at j = 3667: u = 35 + 3667*256 = 938787, B = 540741394, arrivals 80/80. -/
theorem cell7_arrivals :
    iter 80 540741394 = 1 ∧ iter 80 4866672545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540741394 ↔ P 4866672545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 182706293. -/
theorem cell7_meet : iter 19 540741394 = iter 19 4866672545 := by
  decide +kernel
/-- Cell 8 at j = 3667: u = 419 + 3667*512 = 1877923, B = 1081683730, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1081683730 = 1 ∧ iter 127 9735153569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081683730 ↔ P 9735153569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 105, value 173. -/
theorem cell8_meet : iter 105 1081683730 = iter 105 9735153569 := by
  decide +kernel
/-- Cell 9 at j = 3667: u = 675 + 3667*1024 = 3755683, B = 2163273490, arrivals 166/131. -/
theorem cell9_arrivals :
    iter 166 2163273490 = 1 ∧ iter 131 19469461409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2163273490 ↔ P 19469461409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2163273490 ≠ iter k 19469461409 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3667: u = 163 + 3667*2048 = 7510179, B = 4325863186, arrivals 83/186. -/
theorem cell10_arrivals :
    iter 83 4325863186 = 1 ∧ iter 186 38932768673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4325863186 ↔ P 38932768673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4325863186 ≠ iter k 38932768673 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3667: u = 1187 + 3667*4096 = 15021219, B = 8652222226, arrivals 98/271. -/
theorem cell11_arrivals :
    iter 98 8652222226 = 1 ∧ iter 271 77870000033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8652222226 ↔ P 77870000033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8652222226 ≠ iter k 77870000033 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3667: u = 7331 + 3667*8192 = 30047395, B = 17307299602, arrivals 207/207. -/
theorem cell12_arrivals :
    iter 207 17307299602 = 1 ∧ iter 207 155765696417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17307299602 ↔ P 155765696417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 85, value 3965132. -/
theorem cell12_meet : iter 85 17307299602 = iter 85 155765696417 := by
  decide +kernel
/-- Cell 13 at j = 3667: u = 3235 + 3667*16384 = 60083363, B = 34608017170, arrivals 100/170. -/
theorem cell13_arrivals :
    iter 100 34608017170 = 1 ∧ iter 170 311472154529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34608017170 ↔ P 311472154529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 169, value 2. -/
theorem cell13_meet : iter 169 34608017170 = iter 169 311472154529 := by
  decide +kernel
/-- Cell 14 at j = 3667: u = 11427 + 3667*32768 = 120171683, B = 69218889490, arrivals 101/171. -/
theorem cell14_arrivals :
    iter 101 69218889490 = 1 ∧ iter 171 622970005409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69218889490 ↔ P 622970005409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 170, value 2. -/
theorem cell14_meet : iter 170 69218889490 = iter 170 622970005409 := by
  decide +kernel
/-- Cell 16 at j = 3667: u = 27811 + 3667*131072 = 480668835, B = 276865249042, arrivals 200/200. -/
theorem cell16_arrivals :
    iter 200 276865249042 = 1 ∧ iter 200 2491787241377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276865249042 ↔ P 2491787241377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1233292655. -/
theorem cell16_meet : iter 30 276865249042 = iter 30 2491787241377 := by
  decide +kernel
/-- Cell 17 at j = 3667: u = 224419 + 3667*262144 = 961506467, B = 553827725074, arrivals 104/204. -/
theorem cell17_arrivals :
    iter 104 553827725074 = 1 ∧ iter 204 4984449525665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553827725074 ↔ P 4984449525665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 203, value 2. -/
theorem cell17_meet : iter 203 553827725074 = iter 203 4984449525665 := by
  decide +kernel
/-- Cell 18 at j = 3667: u = 93347 + 3667*524288 = 1922657443, B = 1107450687250, arrivals 213/105. -/
theorem cell18_arrivals :
    iter 213 1107450687250 = 1 ∧ iter 105 9967056185249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107450687250 ↔ P 9967056185249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1107450687250 = iter 212 9967056185249 := by
  decide +kernel
/-- Cell 28 at j = 3667: u = 409824419 + 3667*452984832 = 1661505203363, B = 957026997137170, arrivals 199/275. -/
theorem cell28_arrivals :
    iter 199 957026997137170 = 1 ∧ iter 275 8613242974234529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957026997137170 ↔ P 8613242974234529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 957026997137170 = iter 274 8613242974234529 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3667: [0, 3, 4, 9, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4224466 ≠ iter k 38020193 ∧
    iter k 33801490 ≠ iter k 304213409 ∧
    iter k 67601170 ≠ iter k 608410529 ∧
    iter k 2163273490 ≠ iter k 19469461409 ∧
    iter k 4325863186 ≠ iter k 38932768673 ∧
    iter k 8652222226 ≠ iter k 77870000033 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3667
