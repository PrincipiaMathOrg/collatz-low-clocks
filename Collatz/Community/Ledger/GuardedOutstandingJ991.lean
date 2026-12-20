set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 991.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 991, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 991 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 991.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ991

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










/-- Cell 0 at j = 991: u = 0 + 991*2 = 1982, B = 1141714, arrivals 87/182. -/
theorem cell0_arrivals :
    iter 87 1141714 = 1 ∧ iter 182 10275425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1141714 ↔ P 10275425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1141714 ≠ iter k 10275425 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 991: u = 1 + 991*4 = 3965, B = 2283922, arrivals 45/107. -/
theorem cell1_arrivals :
    iter 45 2283922 = 1 ∧ iter 107 20555297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2283922 ↔ P 20555297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 106, value 2. -/
theorem cell1_meet : iter 106 2283922 = iter 106 20555297 := by
  decide +kernel
/-- Cell 2 at j = 991: u = 7 + 991*8 = 7935, B = 4570642, arrivals 157/157. -/
theorem cell2_arrivals :
    iter 157 4570642 = 1 ∧ iter 157 41135777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4570642 ↔ P 41135777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 21, value 386084. -/
theorem cell2_meet : iter 21 4570642 = iter 21 41135777 := by
  decide +kernel
/-- Cell 3 at j = 991: u = 11 + 991*16 = 15867, B = 9139474, arrivals 90/166. -/
theorem cell3_arrivals :
    iter 90 9139474 = 1 ∧ iter 166 82255265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9139474 ↔ P 82255265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 9139474 = iter 165 82255265 := by
  decide +kernel
/-- Cell 4 at j = 991: u = 19 + 991*32 = 31731, B = 18277138, arrivals 59/110. -/
theorem cell4_arrivals :
    iter 59 18277138 = 1 ∧ iter 110 164494241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18277138 ↔ P 164494241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18277138 ≠ iter k 164494241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 991: u = 3 + 991*64 = 63427, B = 36534034, arrivals 176/160. -/
theorem cell5_arrivals :
    iter 176 36534034 = 1 ∧ iter 160 328806305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36534034 ↔ P 328806305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 36534034 = iter 175 328806305 := by
  decide +kernel
/-- Cell 6 at j = 991: u = 99 + 991*128 = 126947, B = 73121554, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 73121554 = 1 ∧ iter 150 658093985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73121554 ↔ P 658093985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 1544150. -/
theorem cell6_meet : iter 23 73121554 = iter 23 658093985 := by
  decide +kernel
/-- Cell 7 at j = 991: u = 35 + 991*256 = 253731, B = 146149138, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 146149138 = 1 ∧ iter 151 1315342241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146149138 ↔ P 1315342241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 32920688. -/
theorem cell7_meet : iter 18 146149138 = iter 18 1315342241 := by
  decide +kernel
/-- Cell 8 at j = 991: u = 419 + 991*512 = 507811, B = 292499218, arrivals 152/114. -/
theorem cell8_arrivals :
    iter 152 292499218 = 1 ∧ iter 114 2632492961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292499218 ↔ P 2632492961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 292499218 = iter 151 2632492961 := by
  decide +kernel
/-- Cell 9 at j = 991: u = 675 + 991*1024 = 1015459, B = 584904466, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 584904466 = 1 ∧ iter 172 5264140193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584904466 ↔ P 5264140193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 68699. -/
theorem cell9_meet : iter 40 584904466 = iter 40 5264140193 := by
  decide +kernel
/-- Cell 10 at j = 991: u = 163 + 991*2048 = 2029731, B = 1169125138, arrivals 192/119. -/
theorem cell10_arrivals :
    iter 192 1169125138 = 1 ∧ iter 119 10522126241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169125138 ↔ P 10522126241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1169125138 ≠ iter k 10522126241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 991: u = 1187 + 991*4096 = 4060323, B = 2338746130, arrivals 182/182. -/
theorem cell11_arrivals :
    iter 182 2338746130 = 1 ∧ iter 182 21048715169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2338746130 ↔ P 21048715169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 101, value 482780. -/
theorem cell11_meet : iter 101 2338746130 = iter 101 21048715169 := by
  decide +kernel
/-- Cell 12 at j = 991: u = 7331 + 991*8192 = 8125603, B = 4680347410, arrivals 164/221. -/
theorem cell12_arrivals :
    iter 164 4680347410 = 1 ∧ iter 221 42123126689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4680347410 ↔ P 42123126689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4680347410 ≠ iter k 42123126689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 991: u = 3235 + 991*16384 = 16239779, B = 9354112786, arrivals 157/176. -/
theorem cell13_arrivals :
    iter 157 9354112786 = 1 ∧ iter 176 84187015073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9354112786 ↔ P 84187015073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9354112786 ≠ iter k 84187015073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 991: u = 11427 + 991*32768 = 32484515, B = 18711080722, arrivals 177/196. -/
theorem cell14_arrivals :
    iter 177 18711080722 = 1 ∧ iter 196 168399726497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18711080722 ↔ P 168399726497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18711080722 ≠ iter k 168399726497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 991: u = 27811 + 991*131072 = 129920163, B = 74834013970, arrivals 160/141. -/
theorem cell16_arrivals :
    iter 160 74834013970 = 1 ∧ iter 141 673506125729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74834013970 ↔ P 673506125729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 74834013970 ≠ iter k 673506125729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 991: u = 224419 + 991*262144 = 260009123, B = 149765254930, arrivals 199/199. -/
theorem cell17_arrivals :
    iter 199 149765254930 = 1 ∧ iter 199 1347887294369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149765254930 ↔ P 1347887294369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 139, value 182. -/
theorem cell17_meet : iter 139 149765254930 = iter 139 1347887294369 := by
  decide +kernel
/-- Cell 18 at j = 991: u = 93347 + 991*524288 = 519662755, B = 299325746962, arrivals 124/170. -/
theorem cell18_arrivals :
    iter 124 299325746962 = 1 ∧ iter 170 2693931722657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299325746962 ↔ P 2693931722657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 299325746962 = iter 169 2693931722657 := by
  decide +kernel
/-- Cell 28 at j = 991: u = 409824419 + 991*452984832 = 449317792931, B = 258807048728338, arrivals 232/262. -/
theorem cell28_arrivals :
    iter 232 258807048728338 = 1 ∧ iter 262 2329263438555041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258807048728338 ↔ P 2329263438555041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 261, value 2. -/
theorem cell28_meet : iter 261 258807048728338 = iter 261 2329263438555041 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 991: [0, 4, 10, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1141714 ≠ iter k 10275425 ∧
    iter k 18277138 ≠ iter k 164494241 ∧
    iter k 1169125138 ≠ iter k 10522126241 ∧
    iter k 4680347410 ≠ iter k 42123126689 ∧
    iter k 9354112786 ≠ iter k 84187015073 ∧
    iter k 18711080722 ≠ iter k 168399726497 ∧
    iter k 74834013970 ≠ iter k 673506125729 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ991
