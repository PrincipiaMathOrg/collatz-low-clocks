set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 718.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 718, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 718 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 718.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ718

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










/-- Cell 0 at j = 718: u = 0 + 718*2 = 1436, B = 827218, arrivals 161/96. -/
theorem cell0_arrivals :
    iter 161 827218 = 1 ∧ iter 96 7444961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827218 ↔ P 7444961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 827218 ≠ iter k 7444961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 718: u = 1 + 718*4 = 2873, B = 1654930, arrivals 116/116. -/
theorem cell1_arrivals :
    iter 116 1654930 = 1 ∧ iter 116 14894369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1654930 ↔ P 14894369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 24, value 157268. -/
theorem cell1_meet : iter 24 1654930 = iter 24 14894369 := by
  decide +kernel
/-- Cell 2 at j = 718: u = 7 + 718*8 = 5751, B = 3312658, arrivals 98/155. -/
theorem cell2_arrivals :
    iter 98 3312658 = 1 ∧ iter 155 29813921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3312658 ↔ P 29813921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3312658 ≠ iter k 29813921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 718: u = 11 + 718*16 = 11499, B = 6623506, arrivals 110/99. -/
theorem cell3_arrivals :
    iter 110 6623506 = 1 ∧ iter 99 59611553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6623506 ↔ P 59611553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6623506 ≠ iter k 59611553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 718: u = 19 + 718*32 = 22995, B = 13245202, arrivals 165/249. -/
theorem cell4_arrivals :
    iter 165 13245202 = 1 ∧ iter 249 119206817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13245202 ↔ P 119206817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 248, value 2. -/
theorem cell4_meet : iter 248 13245202 = iter 248 119206817 := by
  decide +kernel
/-- Cell 5 at j = 718: u = 3 + 718*64 = 45955, B = 26470162, arrivals 101/204. -/
theorem cell5_arrivals :
    iter 101 26470162 = 1 ∧ iter 204 238231457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26470162 ↔ P 238231457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 26470162 ≠ iter k 238231457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 718: u = 99 + 718*128 = 92003, B = 52993810, arrivals 102/308. -/
theorem cell6_arrivals :
    iter 102 52993810 = 1 ∧ iter 308 476944289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52993810 ↔ P 476944289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 307, value 2. -/
theorem cell6_meet : iter 307 52993810 = iter 307 476944289 := by
  decide +kernel
/-- Cell 7 at j = 718: u = 35 + 718*256 = 183843, B = 105893650, arrivals 103/179. -/
theorem cell7_arrivals :
    iter 103 105893650 = 1 ∧ iter 179 953042849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105893650 ↔ P 953042849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 178, value 2. -/
theorem cell7_meet : iter 178 105893650 = iter 178 953042849 := by
  decide +kernel
/-- Cell 8 at j = 718: u = 419 + 718*512 = 368035, B = 211988242, arrivals 123/123. -/
theorem cell8_arrivals :
    iter 123 211988242 = 1 ∧ iter 123 1907894177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211988242 ↔ P 1907894177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 23875607. -/
theorem cell8_meet : iter 19 211988242 = iter 19 1907894177 := by
  decide +kernel
/-- Cell 9 at j = 718: u = 675 + 718*1024 = 735907, B = 423882514, arrivals 70/189. -/
theorem cell9_arrivals :
    iter 70 423882514 = 1 ∧ iter 189 3814942625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423882514 ↔ P 3814942625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 423882514 ≠ iter k 3814942625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 718: u = 163 + 718*2048 = 1470627, B = 847081234, arrivals 106/209. -/
theorem cell10_arrivals :
    iter 106 847081234 = 1 ∧ iter 209 7623731105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 847081234 ↔ P 7623731105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 847081234 ≠ iter k 7623731105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 718: u = 1187 + 718*4096 = 2942115, B = 1694658322, arrivals 126/137. -/
theorem cell11_arrivals :
    iter 126 1694658322 = 1 ∧ iter 137 15251924897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1694658322 ↔ P 15251924897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1694658322 ≠ iter k 15251924897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 718: u = 7331 + 718*8192 = 5889187, B = 3392171794, arrivals 108/108. -/
theorem cell12_arrivals :
    iter 108 3392171794 = 1 ∧ iter 108 30529546145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3392171794 ↔ P 30529546145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 101. -/
theorem cell12_meet : iter 90 3392171794 = iter 90 30529546145 := by
  decide +kernel
/-- Cell 13 at j = 718: u = 3235 + 718*16384 = 11766947, B = 6777761554, arrivals 174/109. -/
theorem cell13_arrivals :
    iter 174 6777761554 = 1 ∧ iter 109 60999853985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6777761554 ↔ P 60999853985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 6777761554 ≠ iter k 60999853985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 718: u = 11427 + 718*32768 = 23538851, B = 13558378258, arrivals 148/175. -/
theorem cell14_arrivals :
    iter 148 13558378258 = 1 ∧ iter 175 122025404321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13558378258 ↔ P 122025404321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13558378258 ≠ iter k 122025404321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 718: u = 27811 + 718*131072 = 94137507, B = 54223204114, arrivals 150/196. -/
theorem cell16_arrivals :
    iter 150 54223204114 = 1 ∧ iter 196 488008837025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54223204114 ↔ P 488008837025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 195, value 2. -/
theorem cell16_meet : iter 195 54223204114 = iter 195 488008837025 := by
  decide +kernel
/-- Cell 17 at j = 718: u = 224419 + 718*262144 = 188443811, B = 108543635218, arrivals 78/197. -/
theorem cell17_arrivals :
    iter 78 108543635218 = 1 ∧ iter 197 976892716961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108543635218 ↔ P 976892716961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 108543635218 ≠ iter k 976892716961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 718: u = 93347 + 718*524288 = 376532131, B = 216882507538, arrivals 114/114. -/
theorem cell18_arrivals :
    iter 114 216882507538 = 1 ∧ iter 114 1951942567841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216882507538 ↔ P 1951942567841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 6800564. -/
theorem cell18_meet : iter 53 216882507538 = iter 53 1951942567841 := by
  decide +kernel
/-- Cell 28 at j = 718: u = 409824419 + 718*452984832 = 325652933795, B = 187576089866002, arrivals 222/260. -/
theorem cell28_arrivals :
    iter 222 187576089866002 = 1 ∧ iter 260 1688184808794017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187576089866002 ↔ P 1688184808794017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 259, value 2. -/
theorem cell28_meet : iter 259 187576089866002 = iter 259 1688184808794017 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 718: [0, 2, 3, 5, 9, 10, 11, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 827218 ≠ iter k 7444961 ∧
    iter k 3312658 ≠ iter k 29813921 ∧
    iter k 6623506 ≠ iter k 59611553 ∧
    iter k 26470162 ≠ iter k 238231457 ∧
    iter k 423882514 ≠ iter k 3814942625 ∧
    iter k 847081234 ≠ iter k 7623731105 ∧
    iter k 1694658322 ≠ iter k 15251924897 ∧
    iter k 6777761554 ≠ iter k 60999853985 ∧
    iter k 13558378258 ≠ iter k 122025404321 ∧
    iter k 108543635218 ≠ iter k 976892716961 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ718
