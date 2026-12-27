set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3158.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3158, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3158 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3158.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3158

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










/-- Cell 0 at j = 3158: u = 0 + 3158*2 = 6316, B = 3638098, arrivals 133/114. -/
theorem cell0_arrivals :
    iter 133 3638098 = 1 ∧ iter 114 32742881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3638098 ↔ P 32742881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3638098 ≠ iter k 32742881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3158: u = 1 + 3158*4 = 12633, B = 7276690, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 7276690 = 1 ∧ iter 80 65490209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7276690 ↔ P 65490209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 1092737. -/
theorem cell1_meet : iter 17 7276690 = iter 17 65490209 := by
  decide +kernel
/-- Cell 2 at j = 3158: u = 7 + 3158*8 = 25271, B = 14556178, arrivals 116/130. -/
theorem cell2_arrivals :
    iter 116 14556178 = 1 ∧ iter 130 131005601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14556178 ↔ P 131005601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 14556178 = iter 129 131005601 := by
  decide +kernel
/-- Cell 3 at j = 3158: u = 11 + 3158*16 = 50539, B = 29110546, arrivals 82/155. -/
theorem cell3_arrivals :
    iter 82 29110546 = 1 ∧ iter 155 261994913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29110546 ↔ P 261994913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29110546 ≠ iter k 261994913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3158: u = 19 + 3158*32 = 101075, B = 58219282, arrivals 80/156. -/
theorem cell4_arrivals :
    iter 80 58219282 = 1 ∧ iter 156 523973537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58219282 ↔ P 523973537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 155, value 2. -/
theorem cell4_meet : iter 155 58219282 = iter 155 523973537 := by
  decide +kernel
/-- Cell 5 at j = 3158: u = 3 + 3158*64 = 202115, B = 116418322, arrivals 157/119. -/
theorem cell5_arrivals :
    iter 157 116418322 = 1 ∧ iter 119 1047764897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116418322 ↔ P 1047764897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 116418322 = iter 156 1047764897 := by
  decide +kernel
/-- Cell 6 at j = 3158: u = 99 + 3158*128 = 404323, B = 232890130, arrivals 120/85. -/
theorem cell6_arrivals :
    iter 120 232890130 = 1 ∧ iter 85 2096011169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232890130 ↔ P 2096011169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 232890130 ≠ iter k 2096011169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3158: u = 35 + 3158*256 = 808483, B = 465686290, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 465686290 = 1 ∧ iter 159 4191176609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465686290 ↔ P 4191176609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 66, value 3899. -/
theorem cell7_meet : iter 66 465686290 = iter 66 4191176609 := by
  decide +kernel
/-- Cell 8 at j = 3158: u = 419 + 3158*512 = 1617315, B = 931573522, arrivals 206/136. -/
theorem cell8_arrivals :
    iter 206 931573522 = 1 ∧ iter 136 8384161697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931573522 ↔ P 8384161697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 931573522 = iter 205 8384161697 := by
  decide +kernel
/-- Cell 9 at j = 3158: u = 675 + 3158*1024 = 3234467, B = 1863053074, arrivals 153/218. -/
theorem cell9_arrivals :
    iter 153 1863053074 = 1 ∧ iter 218 16767477665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1863053074 ↔ P 16767477665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1863053074 ≠ iter k 16767477665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3158: u = 163 + 3158*2048 = 6467747, B = 3725422354, arrivals 162/124. -/
theorem cell10_arrivals :
    iter 162 3725422354 = 1 ∧ iter 124 33528801185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3725422354 ↔ P 33528801185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 3725422354 = iter 161 33528801185 := by
  decide +kernel
/-- Cell 11 at j = 3158: u = 1187 + 3158*4096 = 12936355, B = 7451340562, arrivals 163/155. -/
theorem cell11_arrivals :
    iter 163 7451340562 = 1 ∧ iter 155 67062065057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7451340562 ↔ P 67062065057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7451340562 = iter 162 67062065057 := by
  decide +kernel
/-- Cell 12 at j = 3158: u = 7331 + 3158*8192 = 25877667, B = 14905536274, arrivals 202/202. -/
theorem cell12_arrivals :
    iter 202 14905536274 = 1 ∧ iter 202 134149826465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14905536274 ↔ P 134149826465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 2804267. -/
theorem cell12_meet : iter 52 14905536274 = iter 52 134149826465 := by
  decide +kernel
/-- Cell 13 at j = 3158: u = 3235 + 3158*16384 = 51743907, B = 29804490514, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 29804490514 = 1 ∧ iter 127 268240414625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29804490514 ↔ P 268240414625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 7476392. -/
theorem cell13_meet : iter 50 29804490514 = iter 50 268240414625 := by
  decide +kernel
/-- Cell 14 at j = 3158: u = 11427 + 3158*32768 = 103492771, B = 59611836178, arrivals 93/204. -/
theorem cell14_arrivals :
    iter 93 59611836178 = 1 ∧ iter 204 536506525601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59611836178 ↔ P 536506525601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59611836178 ≠ iter k 536506525601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3158: u = 27811 + 3158*131072 = 413953187, B = 238437035794, arrivals 160/244. -/
theorem cell16_arrivals :
    iter 160 238437035794 = 1 ∧ iter 244 2145933322145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238437035794 ↔ P 2145933322145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 238437035794 = iter 243 2145933322145 := by
  decide +kernel
/-- Cell 17 at j = 3158: u = 224419 + 3158*262144 = 828075171, B = 476971298578, arrivals 207/169. -/
theorem cell17_arrivals :
    iter 207 476971298578 = 1 ∧ iter 169 4292741687201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476971298578 ↔ P 4292741687201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 206, value 2. -/
theorem cell17_meet : iter 206 476971298578 = iter 206 4292741687201 := by
  decide +kernel
/-- Cell 18 at j = 3158: u = 93347 + 3158*524288 = 1655794851, B = 953737834258, arrivals 132/151. -/
theorem cell18_arrivals :
    iter 132 953737834258 = 1 ∧ iter 151 8583640508321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953737834258 ↔ P 8583640508321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 953737834258 ≠ iter k 8583640508321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3158: u = 409824419 + 3158*452984832 = 1430935923875, B = 824219092152082, arrivals 240/221. -/
theorem cell28_arrivals :
    iter 240 824219092152082 = 1 ∧ iter 221 7417971829368737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824219092152082 ↔ P 7417971829368737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 824219092152082 ≠ iter k 7417971829368737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3158: [0, 3, 6, 9, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3638098 ≠ iter k 32742881 ∧
    iter k 29110546 ≠ iter k 261994913 ∧
    iter k 232890130 ≠ iter k 2096011169 ∧
    iter k 1863053074 ≠ iter k 16767477665 ∧
    iter k 59611836178 ≠ iter k 536506525601 ∧
    iter k 953737834258 ≠ iter k 8583640508321 ∧
    iter k 824219092152082 ≠ iter k 7417971829368737 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3158
