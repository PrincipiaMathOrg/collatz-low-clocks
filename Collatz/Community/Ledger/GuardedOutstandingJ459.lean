set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 459.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 459, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 459 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 459.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ459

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










/-- Cell 0 at j = 459: u = 0 + 459*2 = 918, B = 528850, arrivals 108/108. -/
theorem cell0_arrivals :
    iter 108 528850 = 1 ∧ iter 108 4759649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528850 ↔ P 4759649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 20. -/
theorem cell0_meet : iter 102 528850 = iter 102 4759649 := by
  decide +kernel
/-- Cell 1 at j = 459: u = 1 + 459*4 = 1837, B = 1058194, arrivals 52/117. -/
theorem cell1_arrivals :
    iter 52 1058194 = 1 ∧ iter 117 9523745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058194 ↔ P 9523745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1058194 ≠ iter k 9523745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 459: u = 7 + 459*8 = 3679, B = 2119186, arrivals 129/118. -/
theorem cell2_arrivals :
    iter 129 2119186 = 1 ∧ iter 118 19072673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2119186 ↔ P 19072673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2119186 ≠ iter k 19072673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 459: u = 11 + 459*16 = 7355, B = 4236562, arrivals 103/149. -/
theorem cell3_arrivals :
    iter 103 4236562 = 1 ∧ iter 149 38129057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4236562 ↔ P 38129057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 4236562 = iter 148 38129057 := by
  decide +kernel
/-- Cell 4 at j = 459: u = 19 + 459*32 = 14707, B = 8471314, arrivals 177/161. -/
theorem cell4_arrivals :
    iter 177 8471314 = 1 ∧ iter 161 76241825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8471314 ↔ P 76241825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 8471314 = iter 176 76241825 := by
  decide +kernel
/-- Cell 5 at j = 459: u = 3 + 459*64 = 29379, B = 16922386, arrivals 197/75. -/
theorem cell5_arrivals :
    iter 197 16922386 = 1 ∧ iter 75 152301473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16922386 ↔ P 152301473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 16922386 = iter 196 152301473 := by
  decide +kernel
/-- Cell 6 at j = 459: u = 99 + 459*128 = 58851, B = 33898258, arrivals 125/160. -/
theorem cell6_arrivals :
    iter 125 33898258 = 1 ∧ iter 160 305084321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33898258 ↔ P 305084321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 33898258 ≠ iter k 305084321 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 459: u = 35 + 459*256 = 117539, B = 67702546, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 67702546 = 1 ∧ iter 123 609322913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67702546 ↔ P 609322913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 55, value 14330. -/
theorem cell7_meet : iter 55 67702546 = iter 55 609322913 := by
  decide +kernel
/-- Cell 8 at j = 459: u = 419 + 459*512 = 235427, B = 135606034, arrivals 135/108. -/
theorem cell8_arrivals :
    iter 135 135606034 = 1 ∧ iter 108 1220454305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135606034 ↔ P 1220454305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 135606034 ≠ iter k 1220454305 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 459: u = 675 + 459*1024 = 470691, B = 271118098, arrivals 136/182. -/
theorem cell9_arrivals :
    iter 136 271118098 = 1 ∧ iter 182 2440062881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271118098 ↔ P 2440062881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 271118098 = iter 181 2440062881 := by
  decide +kernel
/-- Cell 10 at j = 459: u = 163 + 459*2048 = 940195, B = 541552402, arrivals 126/137. -/
theorem cell10_arrivals :
    iter 126 541552402 = 1 ∧ iter 137 4873971617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541552402 ↔ P 4873971617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 541552402 ≠ iter k 4873971617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 459: u = 1187 + 459*4096 = 1881251, B = 1083600658, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 1083600658 = 1 ∧ iter 184 9752405921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083600658 ↔ P 9752405921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 644312. -/
theorem cell11_meet : iter 44 1083600658 = iter 44 9752405921 := by
  decide +kernel
/-- Cell 12 at j = 459: u = 7331 + 459*8192 = 3767459, B = 2170056466, arrivals 166/96. -/
theorem cell12_arrivals :
    iter 166 2170056466 = 1 ∧ iter 96 19530508193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2170056466 ↔ P 19530508193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 2170056466 = iter 165 19530508193 := by
  decide +kernel
/-- Cell 13 at j = 459: u = 3235 + 459*16384 = 7523491, B = 4333530898, arrivals 97/97. -/
theorem cell13_arrivals :
    iter 97 4333530898 = 1 ∧ iter 97 39001778081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4333530898 ↔ P 39001778081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 56, value 458603. -/
theorem cell13_meet : iter 56 4333530898 = iter 56 39001778081 := by
  decide +kernel
/-- Cell 14 at j = 459: u = 11427 + 459*32768 = 15051939, B = 8669916946, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 8669916946 = 1 ∧ iter 187 78029252513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8669916946 ↔ P 78029252513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 489890. -/
theorem cell14_meet : iter 68 8669916946 = iter 68 78029252513 := by
  decide +kernel
/-- Cell 16 at j = 459: u = 27811 + 459*131072 = 60189859, B = 34669358866, arrivals 170/189. -/
theorem cell16_arrivals :
    iter 170 34669358866 = 1 ∧ iter 189 312024229793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34669358866 ↔ P 312024229793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 34669358866 ≠ iter k 312024229793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 459: u = 224419 + 459*262144 = 120548515, B = 69435944722, arrivals 171/171. -/
theorem cell17_arrivals :
    iter 171 69435944722 = 1 ∧ iter 171 624923502497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69435944722 ↔ P 624923502497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 12233117. -/
theorem cell17_meet : iter 41 69435944722 = iter 41 624923502497 := by
  decide +kernel
/-- Cell 18 at j = 459: u = 93347 + 459*524288 = 240741539, B = 138667126546, arrivals 134/172. -/
theorem cell18_arrivals :
    iter 134 138667126546 = 1 ∧ iter 172 1248004138913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138667126546 ↔ P 1248004138913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 138667126546 = iter 171 1248004138913 := by
  decide +kernel
/-- Cell 28 at j = 459: u = 409824419 + 459*452984832 = 208329862307, B = 119998000688914, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 119998000688914 = 1 ∧ iter 204 1079982006200225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119998000688914 ↔ P 1079982006200225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 44695190. -/
theorem cell28_meet : iter 80 119998000688914 = iter 80 1079982006200225 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 459: [1, 2, 6, 8, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1058194 ≠ iter k 9523745 ∧
    iter k 2119186 ≠ iter k 19072673 ∧
    iter k 33898258 ≠ iter k 305084321 ∧
    iter k 135606034 ≠ iter k 1220454305 ∧
    iter k 541552402 ≠ iter k 4873971617 ∧
    iter k 34669358866 ≠ iter k 312024229793 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ459
