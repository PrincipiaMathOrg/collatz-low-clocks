set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 88.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 88, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 88 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 88.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ88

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










/-- Cell 0 at j = 88: u = 0 + 88*2 = 176, B = 101458, arrivals 131/131. -/
theorem cell0_arrivals :
    iter 131 101458 = 1 ∧ iter 131 913121 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101458 ↔ P 913121 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 20. -/
theorem cell0_meet : iter 125 101458 = iter 125 913121 := by
  decide +kernel
/-- Cell 1 at j = 88: u = 1 + 88*4 = 353, B = 203410, arrivals 113/43. -/
theorem cell1_arrivals :
    iter 113 203410 = 1 ∧ iter 43 1830689 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203410 ↔ P 1830689 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 203410 = iter 112 1830689 := by
  decide +kernel
/-- Cell 2 at j = 88: u = 7 + 88*8 = 711, B = 409618, arrivals 57/109. -/
theorem cell2_arrivals :
    iter 57 409618 = 1 ∧ iter 109 3686561 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409618 ↔ P 3686561 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 409618 = iter 108 3686561 := by
  decide +kernel
/-- Cell 3 at j = 88: u = 11 + 88*16 = 1419, B = 817426, arrivals 96/142. -/
theorem cell3_arrivals :
    iter 96 817426 = 1 ∧ iter 142 7356833 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817426 ↔ P 7356833 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 817426 = iter 141 7356833 := by
  decide +kernel
/-- Cell 4 at j = 88: u = 19 + 88*32 = 2835, B = 1633042, arrivals 46/81. -/
theorem cell4_arrivals :
    iter 46 1633042 = 1 ∧ iter 81 14697377 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1633042 ↔ P 14697377 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 1633042 ≠ iter k 14697377 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 88: u = 3 + 88*64 = 5635, B = 3245842, arrivals 109/117. -/
theorem cell5_arrivals :
    iter 109 3245842 = 1 ∧ iter 117 29212577 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3245842 ↔ P 29212577 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 3245842 = iter 116 29212577 := by
  decide +kernel
/-- Cell 6 at j = 88: u = 99 + 88*128 = 11363, B = 6545170, arrivals 110/99. -/
theorem cell6_arrivals :
    iter 110 6545170 = 1 ∧ iter 99 58906529 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6545170 ↔ P 58906529 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 6545170 ≠ iter k 58906529 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 88: u = 35 + 88*256 = 22563, B = 12996370, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 12996370 = 1 ∧ iter 73 116967329 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12996370 ↔ P 116967329 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1301105. -/
theorem cell7_meet : iter 16 12996370 = iter 16 116967329 := by
  decide +kernel
/-- Cell 8 at j = 88: u = 419 + 88*512 = 45475, B = 26193682, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 26193682 = 1 ∧ iter 93 235743137 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26193682 ↔ P 235743137 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 1966745. -/
theorem cell8_meet : iter 18 26193682 = iter 18 235743137 := by
  decide +kernel
/-- Cell 9 at j = 88: u = 675 + 88*1024 = 90787, B = 52293394, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 52293394 = 1 ∧ iter 140 470640545 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52293394 ↔ P 470640545 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 196544. -/
theorem cell9_meet : iter 35 52293394 = iter 35 470640545 := by
  decide +kernel
/-- Cell 10 at j = 88: u = 163 + 88*2048 = 180387, B = 103902994, arrivals 141/168. -/
theorem cell10_arrivals :
    iter 141 103902994 = 1 ∧ iter 168 935126945 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103902994 ↔ P 935126945 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 103902994 ≠ iter k 935126945 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 88: u = 1187 + 88*4096 = 361635, B = 208301842, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 208301842 = 1 ∧ iter 123 1874716577 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208301842 ↔ P 1874716577 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 695909. -/
theorem cell11_meet : iter 32 208301842 = iter 32 1874716577 := by
  decide +kernel
/-- Cell 12 at j = 88: u = 7331 + 88*8192 = 728227, B = 419458834, arrivals 143/119. -/
theorem cell12_arrivals :
    iter 143 419458834 = 1 ∧ iter 119 3775129505 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419458834 ↔ P 3775129505 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 419458834 = iter 142 3775129505 := by
  decide +kernel
/-- Cell 13 at j = 88: u = 3235 + 88*16384 = 1445027, B = 832335634, arrivals 171/163. -/
theorem cell13_arrivals :
    iter 171 832335634 = 1 ∧ iter 163 7491020705 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832335634 ↔ P 7491020705 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 832335634 = iter 170 7491020705 := by
  decide +kernel
/-- Cell 14 at j = 88: u = 11427 + 88*32768 = 2895011, B = 1667526418, arrivals 137/126. -/
theorem cell14_arrivals :
    iter 137 1667526418 = 1 ∧ iter 126 15007737761 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1667526418 ↔ P 15007737761 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1667526418 ≠ iter k 15007737761 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 88: u = 27811 + 88*131072 = 11562147, B = 6659796754, arrivals 109/174. -/
theorem cell16_arrivals :
    iter 109 6659796754 = 1 ∧ iter 174 59938170785 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6659796754 ↔ P 59938170785 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 6659796754 ≠ iter k 59938170785 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 88: u = 224419 + 88*262144 = 23293091, B = 13416820498, arrivals 102/205. -/
theorem cell17_arrivals :
    iter 102 13416820498 = 1 ∧ iter 205 120751384481 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13416820498 ↔ P 120751384481 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 13416820498 ≠ iter k 120751384481 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 88: u = 93347 + 88*524288 = 46230691, B = 26628878098, arrivals 187/130. -/
theorem cell18_arrivals :
    iter 187 26628878098 = 1 ∧ iter 130 239659902881 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26628878098 ↔ P 239659902881 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 26628878098 ≠ iter k 239659902881 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 88: u = 409824419 + 88*452984832 = 40272489635, B = 23196954029842, arrivals 249/211. -/
theorem cell28_arrivals :
    iter 249 23196954029842 = 1 ∧ iter 211 208772586268577 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23196954029842 ↔ P 208772586268577 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 23196954029842 = iter 248 208772586268577 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 88: [4, 6, 10, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1633042 ≠ iter k 14697377 ∧
    iter k 6545170 ≠ iter k 58906529 ∧
    iter k 103902994 ≠ iter k 935126945 ∧
    iter k 1667526418 ≠ iter k 15007737761 ∧
    iter k 6659796754 ≠ iter k 59938170785 ∧
    iter k 13416820498 ≠ iter k 120751384481 ∧
    iter k 26628878098 ≠ iter k 239659902881 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ88
