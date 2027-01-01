set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 150.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 150, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 150 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 150.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ150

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










/-- Cell 0 at j = 150: u = 0 + 150*2 = 300, B = 172882, arrivals 173/89. -/
theorem cell0_arrivals :
    iter 173 172882 = 1 ∧ iter 89 1555937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172882 ↔ P 1555937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 172882 = iter 172 1555937 := by
  decide +kernel
/-- Cell 1 at j = 150: u = 1 + 150*4 = 601, B = 346258, arrivals 55/109. -/
theorem cell1_arrivals :
    iter 55 346258 = 1 ∧ iter 109 3116321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346258 ↔ P 3116321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 346258 = iter 108 3116321 := by
  decide +kernel
/-- Cell 2 at j = 150: u = 7 + 150*8 = 1207, B = 695314, arrivals 72/118. -/
theorem cell2_arrivals :
    iter 72 695314 = 1 ∧ iter 118 6257825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 695314 ↔ P 6257825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 695314 = iter 117 6257825 := by
  decide +kernel
/-- Cell 3 at j = 150: u = 11 + 150*16 = 2411, B = 1388818, arrivals 122/176. -/
theorem cell3_arrivals :
    iter 122 1388818 = 1 ∧ iter 176 12499361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1388818 ↔ P 12499361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 1388818 = iter 175 12499361 := by
  decide +kernel
/-- Cell 4 at j = 150: u = 19 + 150*32 = 4819, B = 2775826, arrivals 74/107. -/
theorem cell4_arrivals :
    iter 74 2775826 = 1 ∧ iter 107 24982433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2775826 ↔ P 24982433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2775826 ≠ iter k 24982433 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 150: u = 3 + 150*64 = 9603, B = 5531410, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 5531410 = 1 ∧ iter 132 49782689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5531410 ↔ P 49782689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 87608. -/
theorem cell5_meet : iter 25 5531410 = iter 25 49782689 := by
  decide +kernel
/-- Cell 6 at j = 150: u = 99 + 150*128 = 19299, B = 11116306, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 11116306 = 1 ∧ iter 95 100046753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11116306 ↔ P 100046753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 79319. -/
theorem cell6_meet : iter 42 11116306 = iter 42 100046753 := by
  decide +kernel
/-- Cell 7 at j = 150: u = 35 + 150*256 = 38435, B = 22138642, arrivals 180/134. -/
theorem cell7_arrivals :
    iter 180 22138642 = 1 ∧ iter 134 199247777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22138642 ↔ P 199247777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 22138642 = iter 179 199247777 := by
  decide +kernel
/-- Cell 8 at j = 150: u = 419 + 150*512 = 77219, B = 44478226, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 44478226 = 1 ∧ iter 143 400304033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44478226 ↔ P 400304033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 88, value 3827. -/
theorem cell8_meet : iter 88 44478226 = iter 88 400304033 := by
  decide +kernel
/-- Cell 9 at j = 150: u = 675 + 150*1024 = 154275, B = 88862482, arrivals 112/79. -/
theorem cell9_arrivals :
    iter 112 88862482 = 1 ∧ iter 79 799762337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88862482 ↔ P 799762337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 88862482 ≠ iter k 799762337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 150: u = 163 + 150*2048 = 307363, B = 177041170, arrivals 64/213. -/
theorem cell10_arrivals :
    iter 64 177041170 = 1 ∧ iter 213 1593370529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177041170 ↔ P 1593370529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 177041170 ≠ iter k 1593370529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 150: u = 1187 + 150*4096 = 615587, B = 354578194, arrivals 203/65. -/
theorem cell11_arrivals :
    iter 203 354578194 = 1 ∧ iter 65 3191203745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354578194 ↔ P 3191203745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 354578194 = iter 202 3191203745 := by
  decide +kernel
/-- Cell 12 at j = 150: u = 7331 + 150*8192 = 1236131, B = 712011538, arrivals 82/101. -/
theorem cell12_arrivals :
    iter 82 712011538 = 1 ∧ iter 101 6408103841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 712011538 ↔ P 6408103841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 712011538 ≠ iter k 6408103841 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 150: u = 3235 + 150*16384 = 2460835, B = 1417441042, arrivals 116/200. -/
theorem cell13_arrivals :
    iter 116 1417441042 = 1 ∧ iter 200 12756969377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1417441042 ↔ P 12756969377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 1417441042 = iter 199 12756969377 := by
  decide +kernel
/-- Cell 14 at j = 150: u = 11427 + 150*32768 = 4926627, B = 2837737234, arrivals 160/206. -/
theorem cell14_arrivals :
    iter 160 2837737234 = 1 ∧ iter 206 25539635105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2837737234 ↔ P 25539635105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 2837737234 = iter 205 25539635105 := by
  decide +kernel
/-- Cell 16 at j = 150: u = 27811 + 150*131072 = 19688611, B = 11340640018, arrivals 70/162. -/
theorem cell16_arrivals :
    iter 70 11340640018 = 1 ∧ iter 162 102065760161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11340640018 ↔ P 102065760161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 11340640018 = iter 161 102065760161 := by
  decide +kernel
/-- Cell 17 at j = 150: u = 224419 + 150*262144 = 39546019, B = 22778507026, arrivals 152/144. -/
theorem cell17_arrivals :
    iter 152 22778507026 = 1 ∧ iter 144 205006563233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22778507026 ↔ P 205006563233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 151, value 2. -/
theorem cell17_meet : iter 151 22778507026 = iter 151 205006563233 := by
  decide +kernel
/-- Cell 18 at j = 150: u = 93347 + 150*524288 = 78736547, B = 45352251154, arrivals 164/205. -/
theorem cell18_arrivals :
    iter 164 45352251154 = 1 ∧ iter 205 408170260385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45352251154 ↔ P 408170260385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 45352251154 ≠ iter k 408170260385 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 150: u = 409824419 + 150*452984832 = 68357549219, B = 39373948350226, arrivals 226/242. -/
theorem cell28_arrivals :
    iter 226 39373948350226 = 1 ∧ iter 242 354365535152033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39373948350226 ↔ P 354365535152033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 241, value 2. -/
theorem cell28_meet : iter 241 39373948350226 = iter 241 354365535152033 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 150: [4, 9, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2775826 ≠ iter k 24982433 ∧
    iter k 88862482 ≠ iter k 799762337 ∧
    iter k 177041170 ≠ iter k 1593370529 ∧
    iter k 712011538 ≠ iter k 6408103841 ∧
    iter k 45352251154 ≠ iter k 408170260385 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ150
