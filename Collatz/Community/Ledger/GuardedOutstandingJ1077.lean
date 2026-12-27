set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1077.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1077, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1077 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1077.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1077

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










/-- Cell 0 at j = 1077: u = 0 + 1077*2 = 2154, B = 1240786, arrivals 95/160. -/
theorem cell0_arrivals :
    iter 95 1240786 = 1 ∧ iter 160 11167073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1240786 ↔ P 11167073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1240786 ≠ iter k 11167073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1077: u = 1 + 1077*4 = 4309, B = 2482066, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 2482066 = 1 ∧ iter 96 22338593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2482066 ↔ P 22338593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 81, value 38. -/
theorem cell1_meet : iter 81 2482066 = iter 81 22338593 := by
  decide +kernel
/-- Cell 2 at j = 1077: u = 7 + 1077*8 = 8623, B = 4966930, arrivals 62/135. -/
theorem cell2_arrivals :
    iter 62 4966930 = 1 ∧ iter 135 44702369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4966930 ↔ P 44702369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4966930 ≠ iter k 44702369 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1077: u = 11 + 1077*16 = 17243, B = 9932050, arrivals 163/98. -/
theorem cell3_arrivals :
    iter 163 9932050 = 1 ∧ iter 98 89388449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9932050 ↔ P 89388449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9932050 ≠ iter k 89388449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1077: u = 19 + 1077*32 = 34483, B = 19862290, arrivals 248/126. -/
theorem cell4_arrivals :
    iter 248 19862290 = 1 ∧ iter 126 178760609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19862290 ↔ P 178760609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 247, value 2. -/
theorem cell4_meet : iter 247 19862290 = iter 247 178760609 := by
  decide +kernel
/-- Cell 5 at j = 1077: u = 3 + 1077*64 = 68931, B = 39704338, arrivals 81/81. -/
theorem cell5_arrivals :
    iter 81 39704338 = 1 ∧ iter 81 357339041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39704338 ↔ P 357339041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 2829800. -/
theorem cell5_meet : iter 26 39704338 = iter 26 357339041 := by
  decide +kernel
/-- Cell 6 at j = 1077: u = 99 + 1077*128 = 137955, B = 79462162, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 79462162 = 1 ∧ iter 101 715159457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79462162 ↔ P 715159457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 1275707. -/
theorem cell6_meet : iter 44 79462162 = iter 44 715159457 := by
  decide +kernel
/-- Cell 7 at j = 1077: u = 35 + 1077*256 = 275747, B = 158830354, arrivals 102/102. -/
theorem cell7_arrivals :
    iter 102 158830354 = 1 ∧ iter 102 1429473185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158830354 ↔ P 1429473185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 80, value 533. -/
theorem cell7_meet : iter 80 158830354 = iter 80 1429473185 := by
  decide +kernel
/-- Cell 8 at j = 1077: u = 419 + 1077*512 = 551843, B = 317861650, arrivals 206/130. -/
theorem cell8_arrivals :
    iter 206 317861650 = 1 ∧ iter 130 2860754849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317861650 ↔ P 2860754849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 317861650 = iter 205 2860754849 := by
  decide +kernel
/-- Cell 9 at j = 1077: u = 675 + 1077*1024 = 1103523, B = 635629330, arrivals 207/161. -/
theorem cell9_arrivals :
    iter 207 635629330 = 1 ∧ iter 161 5720663969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 635629330 ↔ P 5720663969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 635629330 = iter 206 5720663969 := by
  decide +kernel
/-- Cell 10 at j = 1077: u = 163 + 1077*2048 = 2205859, B = 1270574866, arrivals 86/292. -/
theorem cell10_arrivals :
    iter 86 1270574866 = 1 ∧ iter 292 11435173793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1270574866 ↔ P 11435173793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 291, value 2. -/
theorem cell10_meet : iter 291 1270574866 = iter 291 11435173793 := by
  decide +kernel
/-- Cell 11 at j = 1077: u = 1187 + 1077*4096 = 4412579, B = 2541645586, arrivals 155/171. -/
theorem cell11_arrivals :
    iter 155 2541645586 = 1 ∧ iter 171 22874810273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2541645586 ↔ P 22874810273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 2541645586 = iter 170 22874810273 := by
  decide +kernel
/-- Cell 12 at j = 1077: u = 7331 + 1077*8192 = 8830115, B = 5086146322, arrivals 248/256. -/
theorem cell12_arrivals :
    iter 248 5086146322 = 1 ∧ iter 256 45775316897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5086146322 ↔ P 45775316897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 255, value 2. -/
theorem cell12_meet : iter 255 5086146322 = iter 255 45775316897 := by
  decide +kernel
/-- Cell 13 at j = 1077: u = 3235 + 1077*16384 = 17648803, B = 10165710610, arrivals 165/108. -/
theorem cell13_arrivals :
    iter 165 10165710610 = 1 ∧ iter 108 91491395489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10165710610 ↔ P 91491395489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10165710610 ≠ iter k 91491395489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1077: u = 11427 + 1077*32768 = 35302563, B = 20334276370, arrivals 147/193. -/
theorem cell14_arrivals :
    iter 147 20334276370 = 1 ∧ iter 193 183008487329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20334276370 ↔ P 183008487329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 20334276370 = iter 192 183008487329 := by
  decide +kernel
/-- Cell 16 at j = 1077: u = 27811 + 1077*131072 = 141192355, B = 81326796562, arrivals 138/176. -/
theorem cell16_arrivals :
    iter 138 81326796562 = 1 ∧ iter 176 731941169057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81326796562 ↔ P 731941169057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 81326796562 = iter 175 731941169057 := by
  decide +kernel
/-- Cell 17 at j = 1077: u = 224419 + 1077*262144 = 282553507, B = 162750820114, arrivals 215/196. -/
theorem cell17_arrivals :
    iter 215 162750820114 = 1 ∧ iter 196 1464757381025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162750820114 ↔ P 1464757381025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 162750820114 ≠ iter k 1464757381025 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1077: u = 93347 + 1077*524288 = 564751523, B = 325296877330, arrivals 178/262. -/
theorem cell18_arrivals :
    iter 178 325296877330 = 1 ∧ iter 262 2927671895969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325296877330 ↔ P 2927671895969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 325296877330 = iter 261 2927671895969 := by
  decide +kernel
/-- Cell 28 at j = 1077: u = 409824419 + 1077*452984832 = 488274488483, B = 281246105366290, arrivals 213/221. -/
theorem cell28_arrivals :
    iter 213 281246105366290 = 1 ∧ iter 221 2531214948296609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281246105366290 ↔ P 2531214948296609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 220, value 2. -/
theorem cell28_meet : iter 220 281246105366290 = iter 220 2531214948296609 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1077: [0, 2, 3, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1240786 ≠ iter k 11167073 ∧
    iter k 4966930 ≠ iter k 44702369 ∧
    iter k 9932050 ≠ iter k 89388449 ∧
    iter k 10165710610 ≠ iter k 91491395489 ∧
    iter k 162750820114 ≠ iter k 1464757381025 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1077
