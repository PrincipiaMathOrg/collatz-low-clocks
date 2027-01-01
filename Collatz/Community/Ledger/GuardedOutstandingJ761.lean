set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 761.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 761, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 761 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 761.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ761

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










/-- Cell 0 at j = 761: u = 0 + 761*2 = 1522, B = 876754, arrivals 96/123. -/
theorem cell0_arrivals :
    iter 96 876754 = 1 ∧ iter 123 7890785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876754 ↔ P 7890785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 876754 ≠ iter k 7890785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 761: u = 1 + 761*4 = 3045, B = 1754002, arrivals 59/116. -/
theorem cell1_arrivals :
    iter 59 1754002 = 1 ∧ iter 116 15786017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1754002 ↔ P 15786017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1754002 ≠ iter k 15786017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 761: u = 7 + 761*8 = 6095, B = 3510802, arrivals 106/87. -/
theorem cell2_arrivals :
    iter 106 3510802 = 1 ∧ iter 87 31597217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3510802 ↔ P 31597217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3510802 ≠ iter k 31597217 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 761: u = 11 + 761*16 = 12187, B = 7019794, arrivals 218/118. -/
theorem cell3_arrivals :
    iter 218 7019794 = 1 ∧ iter 118 63178145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7019794 ↔ P 63178145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 217, value 2. -/
theorem cell3_meet : iter 217 7019794 = iter 217 63178145 := by
  decide +kernel
/-- Cell 4 at j = 761: u = 19 + 761*32 = 24371, B = 14037778, arrivals 103/89. -/
theorem cell4_arrivals :
    iter 103 14037778 = 1 ∧ iter 89 126340001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14037778 ↔ P 126340001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 102, value 2. -/
theorem cell4_meet : iter 102 14037778 = iter 102 126340001 := by
  decide +kernel
/-- Cell 5 at j = 761: u = 3 + 761*64 = 48707, B = 28055314, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 28055314 = 1 ∧ iter 128 252497825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28055314 ↔ P 252497825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 2249498. -/
theorem cell5_meet : iter 29 28055314 = iter 29 252497825 := by
  decide +kernel
/-- Cell 6 at j = 761: u = 99 + 761*128 = 97507, B = 56164114, arrivals 137/137. -/
theorem cell6_arrivals :
    iter 137 56164114 = 1 ∧ iter 137 505477025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56164114 ↔ P 505477025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 6325598. -/
theorem cell6_meet : iter 19 56164114 = iter 19 505477025 := by
  decide +kernel
/-- Cell 7 at j = 761: u = 35 + 761*256 = 194851, B = 112234258, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 112234258 = 1 ∧ iter 195 1010108321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112234258 ↔ P 1010108321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 16854149. -/
theorem cell7_meet : iter 17 112234258 = iter 17 1010108321 := by
  decide +kernel
/-- Cell 8 at j = 761: u = 419 + 761*512 = 390051, B = 224669458, arrivals 131/123. -/
theorem cell8_arrivals :
    iter 131 224669458 = 1 ∧ iter 123 2022025121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224669458 ↔ P 2022025121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 224669458 = iter 130 2022025121 := by
  decide +kernel
/-- Cell 9 at j = 761: u = 675 + 761*1024 = 779939, B = 449244946, arrivals 124/94. -/
theorem cell9_arrivals :
    iter 124 449244946 = 1 ∧ iter 94 4043204513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449244946 ↔ P 4043204513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 123, value 2. -/
theorem cell9_meet : iter 123 449244946 = iter 123 4043204513 := by
  decide +kernel
/-- Cell 10 at j = 761: u = 163 + 761*2048 = 1558691, B = 897806098, arrivals 133/133. -/
theorem cell10_arrivals :
    iter 133 897806098 = 1 ∧ iter 133 8080254881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897806098 ↔ P 8080254881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 3374381. -/
theorem cell10_meet : iter 35 897806098 = iter 35 8080254881 := by
  decide +kernel
/-- Cell 11 at j = 761: u = 1187 + 761*4096 = 3118243, B = 1796108050, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 1796108050 = 1 ∧ iter 126 16164972449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1796108050 ↔ P 16164972449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 28447076. -/
theorem cell11_meet : iter 25 1796108050 = iter 25 16164972449 := by
  decide +kernel
/-- Cell 12 at j = 761: u = 7331 + 761*8192 = 6241443, B = 3595071250, arrivals 200/127. -/
theorem cell12_arrivals :
    iter 200 3595071250 = 1 ∧ iter 127 32355641249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3595071250 ↔ P 32355641249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3595071250 ≠ iter k 32355641249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 761: u = 3235 + 761*16384 = 12471459, B = 7183560466, arrivals 112/128. -/
theorem cell13_arrivals :
    iter 112 7183560466 = 1 ∧ iter 128 64652044193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7183560466 ↔ P 64652044193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 127, value 2. -/
theorem cell13_meet : iter 127 7183560466 = iter 127 64652044193 := by
  decide +kernel
/-- Cell 14 at j = 761: u = 11427 + 761*32768 = 24947875, B = 14369976082, arrivals 164/202. -/
theorem cell14_arrivals :
    iter 164 14369976082 = 1 ∧ iter 202 129329784737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14369976082 ↔ P 129329784737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 14369976082 = iter 201 129329784737 := by
  decide +kernel
/-- Cell 16 at j = 761: u = 27811 + 761*131072 = 99773603, B = 57469595410, arrivals 147/204. -/
theorem cell16_arrivals :
    iter 147 57469595410 = 1 ∧ iter 204 517226358689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57469595410 ↔ P 517226358689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 57469595410 ≠ iter k 517226358689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 761: u = 224419 + 761*262144 = 199716003, B = 115036417810, arrivals 105/105. -/
theorem cell17_arrivals :
    iter 105 115036417810 = 1 ∧ iter 105 1035327760289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115036417810 ↔ P 1035327760289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 61, value 126812. -/
theorem cell17_meet : iter 61 115036417810 = iter 61 1035327760289 := by
  decide +kernel
/-- Cell 18 at j = 761: u = 93347 + 761*524288 = 399076515, B = 229868072722, arrivals 206/206. -/
theorem cell18_arrivals :
    iter 206 229868072722 = 1 ∧ iter 206 2068812654497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229868072722 ↔ P 2068812654497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 93, value 68573. -/
theorem cell18_meet : iter 93 229868072722 = iter 93 2068812654497 := by
  decide +kernel
/-- Cell 28 at j = 761: u = 409824419 + 761*452984832 = 345131281571, B = 198795618184978, arrivals 111/111. -/
theorem cell28_arrivals :
    iter 111 198795618184978 = 1 ∧ iter 111 1789160563664801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198795618184978 ↔ P 1789160563664801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 86575430. -/
theorem cell28_meet : iter 56 198795618184978 = iter 56 1789160563664801 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 761: [0, 1, 2, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 876754 ≠ iter k 7890785 ∧
    iter k 1754002 ≠ iter k 15786017 ∧
    iter k 3510802 ≠ iter k 31597217 ∧
    iter k 3595071250 ≠ iter k 32355641249 ∧
    iter k 57469595410 ≠ iter k 517226358689 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ761
