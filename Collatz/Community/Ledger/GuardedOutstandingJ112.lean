set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 112.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 112, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 112 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 112.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ112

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










/-- Cell 0 at j = 112: u = 0 + 112*2 = 224, B = 129106, arrivals 125/71. -/
theorem cell0_arrivals :
    iter 125 129106 = 1 ∧ iter 71 1161953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129106 ↔ P 1161953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 124, value 2. -/
theorem cell0_meet : iter 124 129106 = iter 124 1161953 := by
  decide +kernel
/-- Cell 1 at j = 112: u = 1 + 112*4 = 449, B = 258706, arrivals 53/61. -/
theorem cell1_arrivals :
    iter 53 258706 = 1 ∧ iter 61 2328353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258706 ↔ P 2328353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 60, value 2. -/
theorem cell1_meet : iter 60 258706 = iter 60 2328353 := by
  decide +kernel
/-- Cell 2 at j = 112: u = 7 + 112*8 = 903, B = 520210, arrivals 119/230. -/
theorem cell2_arrivals :
    iter 119 520210 = 1 ∧ iter 230 4681889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520210 ↔ P 4681889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 520210 ≠ iter k 4681889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 112: u = 11 + 112*16 = 1803, B = 1038610, arrivals 109/147. -/
theorem cell3_arrivals :
    iter 109 1038610 = 1 ∧ iter 147 9347489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038610 ↔ P 9347489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 1038610 = iter 146 9347489 := by
  decide +kernel
/-- Cell 4 at j = 112: u = 19 + 112*32 = 3603, B = 2075410, arrivals 110/129. -/
theorem cell4_arrivals :
    iter 110 2075410 = 1 ∧ iter 129 18678689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2075410 ↔ P 18678689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2075410 ≠ iter k 18678689 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 112: u = 3 + 112*64 = 7171, B = 4130578, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 4130578 = 1 ∧ iter 111 37175201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4130578 ↔ P 37175201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 37811. -/
theorem cell5_meet : iter 67 4130578 = iter 67 37175201 := by
  decide +kernel
/-- Cell 6 at j = 112: u = 99 + 112*128 = 14435, B = 8314642, arrivals 123/104. -/
theorem cell6_arrivals :
    iter 123 8314642 = 1 ∧ iter 104 74831777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8314642 ↔ P 74831777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 8314642 ≠ iter k 74831777 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 112: u = 35 + 112*256 = 28707, B = 16535314, arrivals 75/75. -/
theorem cell7_arrivals :
    iter 75 16535314 = 1 ∧ iter 75 148817825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16535314 ↔ P 148817825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 1655399. -/
theorem cell7_meet : iter 16 16535314 = iter 16 148817825 := by
  decide +kernel
/-- Cell 8 at j = 112: u = 419 + 112*512 = 57763, B = 33271570, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 33271570 = 1 ∧ iter 133 299444129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33271570 ↔ P 299444129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 2498186. -/
theorem cell8_meet : iter 18 33271570 = iter 18 299444129 := by
  decide +kernel
/-- Cell 9 at j = 112: u = 675 + 112*1024 = 115363, B = 66449170, arrivals 126/126. -/
theorem cell9_arrivals :
    iter 126 66449170 = 1 ∧ iter 126 598042529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66449170 ↔ P 598042529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 591995. -/
theorem cell9_meet : iter 29 66449170 = iter 29 598042529 := by
  decide +kernel
/-- Cell 10 at j = 112: u = 163 + 112*2048 = 229539, B = 132214546, arrivals 135/303. -/
theorem cell10_arrivals :
    iter 135 132214546 = 1 ∧ iter 303 1189930913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132214546 ↔ P 1189930913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 302, value 2. -/
theorem cell10_meet : iter 302 132214546 = iter 302 1189930913 := by
  decide +kernel
/-- Cell 11 at j = 112: u = 1187 + 112*4096 = 459939, B = 264924946, arrivals 71/174. -/
theorem cell11_arrivals :
    iter 71 264924946 = 1 ∧ iter 174 2384324513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264924946 ↔ P 2384324513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 264924946 ≠ iter k 2384324513 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 112: u = 7331 + 112*8192 = 924835, B = 532705042, arrivals 164/145. -/
theorem cell12_arrivals :
    iter 164 532705042 = 1 ∧ iter 145 4794345377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532705042 ↔ P 4794345377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 532705042 ≠ iter k 4794345377 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 112: u = 3235 + 112*16384 = 1838243, B = 1058828050, arrivals 84/146. -/
theorem cell13_arrivals :
    iter 84 1058828050 = 1 ∧ iter 146 9529452449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1058828050 ↔ P 9529452449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 1058828050 = iter 145 9529452449 := by
  decide +kernel
/-- Cell 14 at j = 112: u = 11427 + 112*32768 = 3681443, B = 2120511250, arrivals 101/158. -/
theorem cell14_arrivals :
    iter 101 2120511250 = 1 ∧ iter 158 19084601249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2120511250 ↔ P 19084601249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2120511250 ≠ iter k 19084601249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 112: u = 27811 + 112*131072 = 14707875, B = 8471736082, arrivals 141/206. -/
theorem cell16_arrivals :
    iter 141 8471736082 = 1 ∧ iter 206 76245624737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8471736082 ↔ P 76245624737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 8471736082 ≠ iter k 76245624737 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 112: u = 224419 + 112*262144 = 29584547, B = 17040699154, arrivals 172/172. -/
theorem cell17_arrivals :
    iter 172 17040699154 = 1 ∧ iter 172 153366292385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17040699154 ↔ P 153366292385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 497. -/
theorem cell17_meet : iter 155 17040699154 = iter 155 153366292385 := by
  decide +kernel
/-- Cell 18 at j = 112: u = 93347 + 112*524288 = 58813603, B = 33876635410, arrivals 151/89. -/
theorem cell18_arrivals :
    iter 151 33876635410 = 1 ∧ iter 89 304889718689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33876635410 ↔ P 304889718689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 33876635410 = iter 150 304889718689 := by
  decide +kernel
/-- Cell 28 at j = 112: u = 409824419 + 112*452984832 = 51144125603, B = 29459016347410, arrivals 224/140. -/
theorem cell28_arrivals :
    iter 224 29459016347410 = 1 ∧ iter 140 265131147126689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29459016347410 ↔ P 265131147126689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 29459016347410 = iter 223 265131147126689 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 112: [2, 4, 6, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 520210 ≠ iter k 4681889 ∧
    iter k 2075410 ≠ iter k 18678689 ∧
    iter k 8314642 ≠ iter k 74831777 ∧
    iter k 264924946 ≠ iter k 2384324513 ∧
    iter k 532705042 ≠ iter k 4794345377 ∧
    iter k 2120511250 ≠ iter k 19084601249 ∧
    iter k 8471736082 ≠ iter k 76245624737 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ112
