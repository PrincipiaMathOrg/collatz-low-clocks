set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4025.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4025, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4025 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4025.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4025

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










/-- Cell 0 at j = 4025: u = 0 + 4025*2 = 8050, B = 4636882, arrivals 38/211. -/
theorem cell0_arrivals :
    iter 38 4636882 = 1 ∧ iter 211 41731937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4636882 ↔ P 41731937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4636882 ≠ iter k 41731937 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4025: u = 1 + 4025*4 = 16101, B = 9274258, arrivals 109/128. -/
theorem cell1_arrivals :
    iter 109 9274258 = 1 ∧ iter 128 83468321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9274258 ↔ P 83468321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9274258 ≠ iter k 83468321 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4025: u = 7 + 4025*8 = 32207, B = 18551314, arrivals 72/137. -/
theorem cell2_arrivals :
    iter 72 18551314 = 1 ∧ iter 137 166961825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18551314 ↔ P 166961825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18551314 ≠ iter k 166961825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4025: u = 11 + 4025*16 = 64411, B = 37100818, arrivals 149/111. -/
theorem cell3_arrivals :
    iter 149 37100818 = 1 ∧ iter 111 333907361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37100818 ↔ P 333907361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 37100818 = iter 148 333907361 := by
  decide +kernel
/-- Cell 4 at j = 4025: u = 19 + 4025*32 = 128819, B = 74199826, arrivals 150/112. -/
theorem cell4_arrivals :
    iter 150 74199826 = 1 ∧ iter 112 667798433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74199826 ↔ P 667798433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 149, value 2. -/
theorem cell4_meet : iter 149 74199826 = iter 149 667798433 := by
  decide +kernel
/-- Cell 5 at j = 4025: u = 3 + 4025*64 = 257603, B = 148379410, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 148379410 = 1 ∧ iter 113 1335414689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148379410 ↔ P 1335414689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 46, value 595532. -/
theorem cell5_meet : iter 46 148379410 = iter 46 1335414689 := by
  decide +kernel
/-- Cell 6 at j = 4025: u = 99 + 4025*128 = 515299, B = 296812306, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 296812306 = 1 ∧ iter 114 2671310753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296812306 ↔ P 2671310753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 33429089. -/
theorem cell6_meet : iter 19 296812306 = iter 19 2671310753 := by
  decide +kernel
/-- Cell 7 at j = 4025: u = 35 + 4025*256 = 1030435, B = 593530642, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 593530642 = 1 ∧ iter 115 5341775777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593530642 ↔ P 5341775777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 89130125. -/
theorem cell7_meet : iter 17 593530642 = iter 17 5341775777 := by
  decide +kernel
/-- Cell 8 at j = 4025: u = 419 + 4025*512 = 2061219, B = 1187262226, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1187262226 = 1 ∧ iter 116 10685360033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187262226 ↔ P 10685360033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 23798900. -/
theorem cell8_meet : iter 31 1187262226 = iter 31 10685360033 := by
  decide +kernel
/-- Cell 9 at j = 4025: u = 675 + 4025*1024 = 4122275, B = 2374430482, arrivals 166/155. -/
theorem cell9_arrivals :
    iter 166 2374430482 = 1 ∧ iter 155 21369874337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2374430482 ↔ P 21369874337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2374430482 ≠ iter k 21369874337 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4025: u = 163 + 4025*2048 = 8243363, B = 4748177170, arrivals 145/102. -/
theorem cell10_arrivals :
    iter 145 4748177170 = 1 ∧ iter 102 42733594529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4748177170 ↔ P 42733594529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4748177170 ≠ iter k 42733594529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4025: u = 1187 + 4025*4096 = 16487587, B = 9496850194, arrivals 165/103. -/
theorem cell11_arrivals :
    iter 165 9496850194 = 1 ∧ iter 103 85471651745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9496850194 ↔ P 85471651745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 9496850194 = iter 164 85471651745 := by
  decide +kernel
/-- Cell 12 at j = 4025: u = 7331 + 4025*8192 = 32980131, B = 18996555538, arrivals 139/223. -/
theorem cell12_arrivals :
    iter 139 18996555538 = 1 ∧ iter 223 170968999841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18996555538 ↔ P 170968999841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 18996555538 = iter 222 170968999841 := by
  decide +kernel
/-- Cell 13 at j = 4025: u = 3235 + 4025*16384 = 65948835, B = 37986529042, arrivals 216/178. -/
theorem cell13_arrivals :
    iter 216 37986529042 = 1 ∧ iter 178 341878761377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37986529042 ↔ P 341878761377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 37986529042 = iter 215 341878761377 := by
  decide +kernel
/-- Cell 14 at j = 4025: u = 11427 + 4025*32768 = 131902627, B = 75975913234, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 75975913234 = 1 ∧ iter 152 683783219105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75975913234 ↔ P 683783219105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 123, value 911. -/
theorem cell14_meet : iter 123 75975913234 = iter 123 683783219105 := by
  decide +kernel
/-- Cell 16 at j = 4025: u = 27811 + 4025*131072 = 527592611, B = 303893344018, arrivals 162/170. -/
theorem cell16_arrivals :
    iter 162 303893344018 = 1 ∧ iter 170 2735040096161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303893344018 ↔ P 2735040096161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 303893344018 = iter 169 2735040096161 := by
  decide +kernel
/-- Cell 17 at j = 4025: u = 224419 + 4025*262144 = 1055354019, B = 607883915026, arrivals 163/163. -/
theorem cell17_arrivals :
    iter 163 607883915026 = 1 ∧ iter 163 5470955235233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607883915026 ↔ P 5470955235233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 61, value 6030956. -/
theorem cell17_meet : iter 61 607883915026 = iter 61 5470955235233 := by
  decide +kernel
/-- Cell 18 at j = 4025: u = 93347 + 4025*524288 = 2110352547, B = 1215563067154, arrivals 126/156. -/
theorem cell18_arrivals :
    iter 126 1215563067154 = 1 ∧ iter 156 10940067604385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1215563067154 ↔ P 10940067604385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 1215563067154 = iter 155 10940067604385 := by
  decide +kernel
/-- Cell 28 at j = 4025: u = 409824419 + 4025*452984832 = 1823673773219, B = 1050436093374226, arrivals 131/280. -/
theorem cell28_arrivals :
    iter 131 1050436093374226 = 1 ∧ iter 280 9453924840368033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1050436093374226 ↔ P 9453924840368033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1050436093374226 ≠ iter k 9453924840368033 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 4025: [0, 1, 2, 9, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4636882 ≠ iter k 41731937 ∧
    iter k 9274258 ≠ iter k 83468321 ∧
    iter k 18551314 ≠ iter k 166961825 ∧
    iter k 2374430482 ≠ iter k 21369874337 ∧
    iter k 4748177170 ≠ iter k 42733594529 ∧
    iter k 1050436093374226 ≠ iter k 9453924840368033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4025
