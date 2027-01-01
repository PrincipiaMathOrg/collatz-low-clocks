set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3604.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3604, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3604 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3604.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3604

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










/-- Cell 0 at j = 3604: u = 0 + 3604*2 = 7208, B = 4151890, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 4151890 = 1 ∧ iter 149 37367009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4151890 ↔ P 37367009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 60, value 2225. -/
theorem cell0_meet : iter 60 4151890 = iter 60 37367009 := by
  decide +kernel
/-- Cell 1 at j = 3604: u = 1 + 3604*4 = 14417, B = 8304274, arrivals 150/107. -/
theorem cell1_arrivals :
    iter 150 8304274 = 1 ∧ iter 107 74738465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8304274 ↔ P 74738465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8304274 ≠ iter k 74738465 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3604: u = 7 + 3604*8 = 28839, B = 16611346, arrivals 132/124. -/
theorem cell2_arrivals :
    iter 132 16611346 = 1 ∧ iter 124 149502113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16611346 ↔ P 149502113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16611346 = iter 131 149502113 := by
  decide +kernel
/-- Cell 3 at j = 3604: u = 11 + 3604*16 = 57675, B = 33220882, arrivals 193/193. -/
theorem cell3_arrivals :
    iter 193 33220882 = 1 ∧ iter 193 298987937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33220882 ↔ P 298987937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 4161314. -/
theorem cell3_meet : iter 87 33220882 = iter 87 298987937 := by
  decide +kernel
/-- Cell 4 at j = 3604: u = 19 + 3604*32 = 115347, B = 66439954, arrivals 134/218. -/
theorem cell4_arrivals :
    iter 134 66439954 = 1 ∧ iter 218 597959585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66439954 ↔ P 597959585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 217, value 2. -/
theorem cell4_meet : iter 217 66439954 = iter 217 597959585 := by
  decide +kernel
/-- Cell 5 at j = 3604: u = 3 + 3604*64 = 230659, B = 132859666, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 132859666 = 1 ∧ iter 89 1195736993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132859666 ↔ P 1195736993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 1895969. -/
theorem cell5_meet : iter 41 132859666 = iter 41 1195736993 := by
  decide +kernel
/-- Cell 6 at j = 3604: u = 99 + 3604*128 = 461411, B = 265772818, arrivals 155/174. -/
theorem cell6_arrivals :
    iter 155 265772818 = 1 ∧ iter 174 2391955361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265772818 ↔ P 2391955361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 265772818 ≠ iter k 2391955361 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3604: u = 35 + 3604*256 = 922659, B = 531451666, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 531451666 = 1 ∧ iter 156 4783064993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531451666 ↔ P 4783064993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53205176. -/
theorem cell7_meet : iter 16 531451666 = iter 16 4783064993 := by
  decide +kernel
/-- Cell 8 at j = 3604: u = 419 + 3604*512 = 1845667, B = 1063104274, arrivals 157/176. -/
theorem cell8_arrivals :
    iter 157 1063104274 = 1 ∧ iter 176 9567938465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063104274 ↔ P 9567938465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1063104274 ≠ iter k 9567938465 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3604: u = 675 + 3604*1024 = 3691171, B = 2126114578, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 2126114578 = 1 ∧ iter 139 19135031201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2126114578 ↔ P 19135031201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 50510666. -/
theorem cell9_meet : iter 26 2126114578 = iter 26 19135031201 := by
  decide +kernel
/-- Cell 10 at j = 3604: u = 163 + 3604*2048 = 7381155, B = 4251545362, arrivals 116/197. -/
theorem cell10_arrivals :
    iter 116 4251545362 = 1 ∧ iter 197 38263908257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4251545362 ↔ P 38263908257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4251545362 ≠ iter k 38263908257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3604: u = 1187 + 3604*4096 = 14763171, B = 8503586578, arrivals 117/160. -/
theorem cell11_arrivals :
    iter 117 8503586578 = 1 ∧ iter 160 76532279201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8503586578 ↔ P 76532279201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8503586578 ≠ iter k 76532279201 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3604: u = 7331 + 3604*8192 = 29531299, B = 17010028306, arrivals 161/207. -/
theorem cell12_arrivals :
    iter 161 17010028306 = 1 ∧ iter 207 153090254753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17010028306 ↔ P 153090254753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17010028306 = iter 206 153090254753 := by
  decide +kernel
/-- Cell 13 at j = 3604: u = 3235 + 3604*16384 = 59051171, B = 34013474578, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 34013474578 = 1 ∧ iter 154 306121271201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34013474578 ↔ P 306121271201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 155675036. -/
theorem cell13_meet : iter 68 34013474578 = iter 68 306121271201 := by
  decide +kernel
/-- Cell 14 at j = 3604: u = 11427 + 3604*32768 = 118107299, B = 68029804306, arrivals 163/204. -/
theorem cell14_arrivals :
    iter 163 68029804306 = 1 ∧ iter 204 612268238753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68029804306 ↔ P 612268238753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68029804306 ≠ iter k 612268238753 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3604: u = 27811 + 3604*131072 = 472411299, B = 272108908306, arrivals 146/165. -/
theorem cell16_arrivals :
    iter 146 272108908306 = 1 ∧ iter 165 2448980174753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272108908306 ↔ P 2448980174753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 272108908306 ≠ iter k 2448980174753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3604: u = 224419 + 3604*262144 = 944991395, B = 544315043602, arrivals 185/193. -/
theorem cell17_arrivals :
    iter 185 544315043602 = 1 ∧ iter 193 4898835392417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544315043602 ↔ P 4898835392417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 544315043602 = iter 192 4898835392417 := by
  decide +kernel
/-- Cell 18 at j = 3604: u = 93347 + 3604*524288 = 1889627299, B = 1088425324306, arrivals 186/205. -/
theorem cell18_arrivals :
    iter 186 1088425324306 = 1 ∧ iter 205 9795827918753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088425324306 ↔ P 9795827918753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1088425324306 ≠ iter k 9795827918753 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3604: u = 409824419 + 3604*452984832 = 1632967158947, B = 940589083553554, arrivals 340/302. -/
theorem cell28_arrivals :
    iter 340 940589083553554 = 1 ∧ iter 302 8465301751981985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940589083553554 ↔ P 8465301751981985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 339, value 2. -/
theorem cell28_meet : iter 339 940589083553554 = iter 339 8465301751981985 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3604: [1, 6, 8, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8304274 ≠ iter k 74738465 ∧
    iter k 265772818 ≠ iter k 2391955361 ∧
    iter k 1063104274 ≠ iter k 9567938465 ∧
    iter k 4251545362 ≠ iter k 38263908257 ∧
    iter k 8503586578 ≠ iter k 76532279201 ∧
    iter k 68029804306 ≠ iter k 612268238753 ∧
    iter k 272108908306 ≠ iter k 2448980174753 ∧
    iter k 1088425324306 ≠ iter k 9795827918753 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3604
