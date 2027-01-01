set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3053.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3053, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3053 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3053.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3053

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










/-- Cell 0 at j = 3053: u = 0 + 3053*2 = 6106, B = 3517138, arrivals 68/101. -/
theorem cell0_arrivals :
    iter 68 3517138 = 1 ∧ iter 101 31654241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3517138 ↔ P 31654241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3517138 ≠ iter k 31654241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3053: u = 1 + 3053*4 = 12213, B = 7034770, arrivals 72/191. -/
theorem cell1_arrivals :
    iter 72 7034770 = 1 ∧ iter 191 63312929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7034770 ↔ P 63312929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7034770 ≠ iter k 63312929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3053: u = 7 + 3053*8 = 24431, B = 14072338, arrivals 73/73. -/
theorem cell2_arrivals :
    iter 73 14072338 = 1 ∧ iter 73 126651041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14072338 ↔ P 126651041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 1128332. -/
theorem cell2_meet : iter 29 14072338 = iter 29 126651041 := by
  decide +kernel
/-- Cell 3 at j = 3053: u = 11 + 3053*16 = 48859, B = 28142866, arrivals 74/136. -/
theorem cell3_arrivals :
    iter 74 28142866 = 1 ∧ iter 136 253285793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28142866 ↔ P 253285793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 28142866 = iter 135 253285793 := by
  decide +kernel
/-- Cell 4 at j = 3053: u = 19 + 3053*32 = 97715, B = 56283922, arrivals 129/75. -/
theorem cell4_arrivals :
    iter 129 56283922 = 1 ∧ iter 75 506555297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56283922 ↔ P 506555297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 128, value 2. -/
theorem cell4_meet : iter 128 56283922 = iter 128 506555297 := by
  decide +kernel
/-- Cell 5 at j = 3053: u = 3 + 3053*64 = 195395, B = 112547602, arrivals 106/233. -/
theorem cell5_arrivals :
    iter 106 112547602 = 1 ∧ iter 233 1012928417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112547602 ↔ P 1012928417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112547602 ≠ iter k 1012928417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3053: u = 99 + 3053*128 = 390883, B = 225148690, arrivals 131/77. -/
theorem cell6_arrivals :
    iter 131 225148690 = 1 ∧ iter 77 2026338209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225148690 ↔ P 2026338209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 225148690 = iter 130 2026338209 := by
  decide +kernel
/-- Cell 7 at j = 3053: u = 35 + 3053*256 = 781603, B = 450203410, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 450203410 = 1 ∧ iter 151 4051830689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450203410 ↔ P 4051830689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 37, value 423020. -/
theorem cell7_meet : iter 37 450203410 = iter 37 4051830689 := by
  decide +kernel
/-- Cell 8 at j = 3053: u = 419 + 3053*512 = 1563555, B = 900607762, arrivals 152/125. -/
theorem cell8_arrivals :
    iter 152 900607762 = 1 ∧ iter 125 8105469857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900607762 ↔ P 8105469857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 900607762 ≠ iter k 8105469857 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3053: u = 675 + 3053*1024 = 3126947, B = 1801121554, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1801121554 = 1 ∧ iter 142 16210093985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1801121554 ↔ P 16210093985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 118, value 692. -/
theorem cell9_meet : iter 118 1801121554 = iter 118 16210093985 := by
  decide +kernel
/-- Cell 10 at j = 3053: u = 163 + 3053*2048 = 6252707, B = 3601559314, arrivals 111/143. -/
theorem cell10_arrivals :
    iter 111 3601559314 = 1 ∧ iter 143 32414033825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3601559314 ↔ P 32414033825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3601559314 = iter 142 32414033825 := by
  decide +kernel
/-- Cell 11 at j = 3053: u = 1187 + 3053*4096 = 12506275, B = 7203614482, arrivals 201/182. -/
theorem cell11_arrivals :
    iter 201 7203614482 = 1 ∧ iter 182 64832530337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7203614482 ↔ P 64832530337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7203614482 ≠ iter k 64832530337 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3053: u = 7331 + 3053*8192 = 25017507, B = 14410084114, arrivals 145/213. -/
theorem cell12_arrivals :
    iter 145 14410084114 = 1 ∧ iter 213 129690757025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14410084114 ↔ P 129690757025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 14410084114 = iter 212 129690757025 := by
  decide +kernel
/-- Cell 13 at j = 3053: u = 3235 + 3053*16384 = 50023587, B = 28813586194, arrivals 249/203. -/
theorem cell13_arrivals :
    iter 249 28813586194 = 1 ∧ iter 203 259322275745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28813586194 ↔ P 259322275745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 248, value 2. -/
theorem cell13_meet : iter 248 28813586194 = iter 248 259322275745 := by
  decide +kernel
/-- Cell 14 at j = 3053: u = 11427 + 3053*32768 = 100052131, B = 57630027538, arrivals 269/115. -/
theorem cell14_arrivals :
    iter 269 57630027538 = 1 ∧ iter 115 518670247841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57630027538 ↔ P 518670247841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 268, value 2. -/
theorem cell14_meet : iter 268 57630027538 = iter 268 518670247841 := by
  decide +kernel
/-- Cell 16 at j = 3053: u = 27811 + 3053*131072 = 400190627, B = 230509801234, arrivals 160/117. -/
theorem cell16_arrivals :
    iter 160 230509801234 = 1 ∧ iter 117 2074588211105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230509801234 ↔ P 2074588211105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 230509801234 ≠ iter k 2074588211105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3053: u = 224419 + 3053*262144 = 800550051, B = 461116829458, arrivals 245/142. -/
theorem cell17_arrivals :
    iter 245 461116829458 = 1 ∧ iter 142 4150051465121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461116829458 ↔ P 4150051465121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 461116829458 ≠ iter k 4150051465121 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3053: u = 93347 + 3053*524288 = 1600744611, B = 922028896018, arrivals 154/349. -/
theorem cell18_arrivals :
    iter 154 922028896018 = 1 ∧ iter 349 8298260064161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 922028896018 ↔ P 8298260064161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 922028896018 ≠ iter k 8298260064161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3053: u = 409824419 + 3053*452984832 = 1383372516515, B = 796822569512722, arrivals 194/240. -/
theorem cell28_arrivals :
    iter 194 796822569512722 = 1 ∧ iter 240 7171403125614497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796822569512722 ↔ P 7171403125614497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 796822569512722 = iter 239 7171403125614497 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3053: [0, 1, 5, 8, 11, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3517138 ≠ iter k 31654241 ∧
    iter k 7034770 ≠ iter k 63312929 ∧
    iter k 112547602 ≠ iter k 1012928417 ∧
    iter k 900607762 ≠ iter k 8105469857 ∧
    iter k 7203614482 ≠ iter k 64832530337 ∧
    iter k 230509801234 ≠ iter k 2074588211105 ∧
    iter k 461116829458 ≠ iter k 4150051465121 ∧
    iter k 922028896018 ≠ iter k 8298260064161 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3053
