set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1513.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1513, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1513 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1513.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1513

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










/-- Cell 0 at j = 1513: u = 0 + 1513*2 = 3026, B = 1743058, arrivals 105/105. -/
theorem cell0_arrivals :
    iter 105 1743058 = 1 ∧ iter 105 15687521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1743058 ↔ P 15687521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 90, value 38. -/
theorem cell0_meet : iter 90 1743058 = iter 90 15687521 := by
  decide +kernel
/-- Cell 1 at j = 1513: u = 1 + 1513*4 = 6053, B = 3486610, arrivals 247/171. -/
theorem cell1_arrivals :
    iter 247 3486610 = 1 ∧ iter 171 31379489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3486610 ↔ P 31379489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 246, value 2. -/
theorem cell1_meet : iter 246 3486610 = iter 246 31379489 := by
  decide +kernel
/-- Cell 2 at j = 1513: u = 7 + 1513*8 = 12111, B = 6976018, arrivals 107/134. -/
theorem cell2_arrivals :
    iter 107 6976018 = 1 ∧ iter 134 62784161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6976018 ↔ P 62784161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6976018 ≠ iter k 62784161 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1513: u = 11 + 1513*16 = 24219, B = 13950226, arrivals 127/108. -/
theorem cell3_arrivals :
    iter 127 13950226 = 1 ∧ iter 108 125552033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13950226 ↔ P 125552033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13950226 ≠ iter k 125552033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1513: u = 19 + 1513*32 = 48435, B = 27898642, arrivals 212/212. -/
theorem cell4_arrivals :
    iter 212 27898642 = 1 ∧ iter 212 251087777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27898642 ↔ P 251087777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 39, value 1592507. -/
theorem cell4_meet : iter 39 27898642 = iter 39 251087777 := by
  decide +kernel
/-- Cell 5 at j = 1513: u = 3 + 1513*64 = 96835, B = 55777042, arrivals 251/175. -/
theorem cell5_arrivals :
    iter 251 55777042 = 1 ∧ iter 175 501993377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55777042 ↔ P 501993377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 250, value 2. -/
theorem cell5_meet : iter 250 55777042 = iter 250 501993377 := by
  decide +kernel
/-- Cell 6 at j = 1513: u = 99 + 1513*128 = 193763, B = 111607570, arrivals 149/149. -/
theorem cell6_arrivals :
    iter 149 111607570 = 1 ∧ iter 149 1004468129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111607570 ↔ P 1004468129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 42423851. -/
theorem cell6_meet : iter 22 111607570 = iter 22 1004468129 := by
  decide +kernel
/-- Cell 7 at j = 1513: u = 35 + 1513*256 = 387363, B = 223121170, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 223121170 = 1 ∧ iter 112 2008090529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223121170 ↔ P 2008090529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 33505967. -/
theorem cell7_meet : iter 17 223121170 = iter 17 2008090529 := by
  decide +kernel
/-- Cell 8 at j = 1513: u = 419 + 1513*512 = 775075, B = 446443282, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 446443282 = 1 ∧ iter 143 4017989537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446443282 ↔ P 4017989537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 25140791. -/
theorem cell8_meet : iter 20 446443282 = iter 20 4017989537 := by
  decide +kernel
/-- Cell 9 at j = 1513: u = 675 + 1513*1024 = 1549987, B = 892792594, arrivals 141/141. -/
theorem cell9_arrivals :
    iter 141 892792594 = 1 ∧ iter 141 8035133345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892792594 ↔ P 8035133345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 25138145. -/
theorem cell9_meet : iter 21 892792594 = iter 21 8035133345 := by
  decide +kernel
/-- Cell 10 at j = 1513: u = 163 + 1513*2048 = 3098787, B = 1784901394, arrivals 180/191. -/
theorem cell10_arrivals :
    iter 180 1784901394 = 1 ∧ iter 191 16064112545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1784901394 ↔ P 16064112545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1784901394 ≠ iter k 16064112545 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1513: u = 1187 + 1513*4096 = 6198435, B = 3570298642, arrivals 284/81. -/
theorem cell11_arrivals :
    iter 284 3570298642 = 1 ∧ iter 81 32132687777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3570298642 ↔ P 32132687777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3570298642 ≠ iter k 32132687777 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1513: u = 7331 + 1513*8192 = 12401827, B = 7143452434, arrivals 258/193. -/
theorem cell12_arrivals :
    iter 258 7143452434 = 1 ∧ iter 193 64291071905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7143452434 ↔ P 64291071905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7143452434 ≠ iter k 64291071905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1513: u = 3235 + 1513*16384 = 24792227, B = 14280322834, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 14280322834 = 1 ∧ iter 145 128522905505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14280322834 ↔ P 128522905505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 71562953. -/
theorem cell13_meet : iter 33 14280322834 = iter 33 128522905505 := by
  decide +kernel
/-- Cell 14 at j = 1513: u = 11427 + 1513*32768 = 49589411, B = 28563500818, arrivals 84/119. -/
theorem cell14_arrivals :
    iter 84 28563500818 = 1 ∧ iter 119 257071507361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28563500818 ↔ P 257071507361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28563500818 ≠ iter k 257071507361 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1513: u = 27811 + 1513*131072 = 198339747, B = 114243694354, arrivals 186/151. -/
theorem cell16_arrivals :
    iter 186 114243694354 = 1 ∧ iter 151 1028193249185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114243694354 ↔ P 1028193249185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 114243694354 ≠ iter k 1028193249185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1513: u = 224419 + 1513*262144 = 396848291, B = 228584615698, arrivals 141/84. -/
theorem cell17_arrivals :
    iter 141 228584615698 = 1 ∧ iter 84 2057261541281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228584615698 ↔ P 2057261541281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 228584615698 ≠ iter k 2057261541281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1513: u = 93347 + 1513*524288 = 793341091, B = 456964468498, arrivals 180/226. -/
theorem cell18_arrivals :
    iter 180 456964468498 = 1 ∧ iter 226 4112680216481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456964468498 ↔ P 4112680216481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 2. -/
theorem cell18_meet : iter 225 456964468498 = iter 225 4112680216481 := by
  decide +kernel
/-- Cell 28 at j = 1513: u = 409824419 + 1513*452984832 = 685775875235, B = 395006904135442, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 395006904135442 = 1 ∧ iter 231 3555062137218977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395006904135442 ↔ P 3555062137218977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 84, value 3065141. -/
theorem cell28_meet : iter 84 395006904135442 = iter 84 3555062137218977 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1513: [2, 3, 10, 11, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6976018 ≠ iter k 62784161 ∧
    iter k 13950226 ≠ iter k 125552033 ∧
    iter k 1784901394 ≠ iter k 16064112545 ∧
    iter k 3570298642 ≠ iter k 32132687777 ∧
    iter k 7143452434 ≠ iter k 64291071905 ∧
    iter k 28563500818 ≠ iter k 257071507361 ∧
    iter k 114243694354 ≠ iter k 1028193249185 ∧
    iter k 228584615698 ≠ iter k 2057261541281 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1513
