set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4044.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4044, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4044 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4044.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4044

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










/-- Cell 0 at j = 4044: u = 0 + 4044*2 = 8088, B = 4658770, arrivals 211/165. -/
theorem cell0_arrivals :
    iter 211 4658770 = 1 ∧ iter 165 41928929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4658770 ↔ P 41928929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 210, value 2. -/
theorem cell0_meet : iter 210 4658770 = iter 210 41928929 := by
  decide +kernel
/-- Cell 1 at j = 4044: u = 1 + 4044*4 = 16177, B = 9318034, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 9318034 = 1 ∧ iter 120 83862305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9318034 ↔ P 83862305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 47, value 56099. -/
theorem cell1_meet : iter 47 9318034 = iter 47 83862305 := by
  decide +kernel
/-- Cell 2 at j = 4044: u = 7 + 4044*8 = 32359, B = 18638866, arrivals 175/121. -/
theorem cell2_arrivals :
    iter 175 18638866 = 1 ∧ iter 121 167749793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18638866 ↔ P 167749793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 18638866 = iter 174 167749793 := by
  decide +kernel
/-- Cell 3 at j = 4044: u = 11 + 4044*16 = 64715, B = 37275922, arrivals 195/195. -/
theorem cell3_arrivals :
    iter 195 37275922 = 1 ∧ iter 195 335483297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37275922 ↔ P 335483297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 54, value 142013. -/
theorem cell3_meet : iter 54 37275922 = iter 54 335483297 := by
  decide +kernel
/-- Cell 4 at j = 4044: u = 19 + 4044*32 = 129427, B = 74550034, arrivals 196/196. -/
theorem cell4_arrivals :
    iter 196 74550034 = 1 ∧ iter 196 670950305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74550034 ↔ P 670950305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 23909924. -/
theorem cell4_meet : iter 27 74550034 = iter 27 670950305 := by
  decide +kernel
/-- Cell 5 at j = 4044: u = 3 + 4044*64 = 258819, B = 149079826, arrivals 178/94. -/
theorem cell5_arrivals :
    iter 178 149079826 = 1 ∧ iter 94 1341718433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149079826 ↔ P 1341718433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 177, value 2. -/
theorem cell5_meet : iter 177 149079826 = iter 177 1341718433 := by
  decide +kernel
/-- Cell 6 at j = 4044: u = 99 + 4044*128 = 517731, B = 298213138, arrivals 152/198. -/
theorem cell6_arrivals :
    iter 152 298213138 = 1 ∧ iter 198 2683918241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298213138 ↔ P 2683918241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 298213138 = iter 197 2683918241 := by
  decide +kernel
/-- Cell 7 at j = 4044: u = 35 + 4044*256 = 1035299, B = 596332306, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 596332306 = 1 ∧ iter 145 5366990753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596332306 ↔ P 5366990753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59700566. -/
theorem cell7_meet : iter 16 596332306 = iter 16 5366990753 := by
  decide +kernel
/-- Cell 8 at j = 4044: u = 419 + 4044*512 = 2070947, B = 1192865554, arrivals 200/97. -/
theorem cell8_arrivals :
    iter 200 1192865554 = 1 ∧ iter 97 10735789985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192865554 ↔ P 10735789985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1192865554 ≠ iter k 10735789985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4044: u = 675 + 4044*1024 = 4141731, B = 2385637138, arrivals 220/201. -/
theorem cell9_arrivals :
    iter 220 2385637138 = 1 ∧ iter 201 21470734241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2385637138 ↔ P 21470734241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2385637138 ≠ iter k 21470734241 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4044: u = 163 + 4044*2048 = 8282275, B = 4770590482, arrivals 99/229. -/
theorem cell10_arrivals :
    iter 99 4770590482 = 1 ∧ iter 229 42935314337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4770590482 ↔ P 42935314337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 228, value 2. -/
theorem cell10_meet : iter 228 4770590482 = iter 228 42935314337 := by
  decide +kernel
/-- Cell 11 at j = 4044: u = 1187 + 4044*4096 = 16565411, B = 9541676818, arrivals 203/203. -/
theorem cell11_arrivals :
    iter 203 9541676818 = 1 ∧ iter 203 85875091361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9541676818 ↔ P 85875091361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 17931071. -/
theorem cell11_meet : iter 36 9541676818 = iter 36 85875091361 := by
  decide +kernel
/-- Cell 12 at j = 4044: u = 7331 + 4044*8192 = 33135779, B = 19086208786, arrivals 101/204. -/
theorem cell12_arrivals :
    iter 101 19086208786 = 1 ∧ iter 204 171775879073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19086208786 ↔ P 171775879073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19086208786 ≠ iter k 171775879073 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4044: u = 3235 + 4044*16384 = 66260131, B = 38165835538, arrivals 262/151. -/
theorem cell13_arrivals :
    iter 262 38165835538 = 1 ∧ iter 151 343492519841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38165835538 ↔ P 343492519841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38165835538 ≠ iter k 343492519841 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4044: u = 11427 + 4044*32768 = 132525219, B = 76334526226, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 76334526226 = 1 ∧ iter 141 687010736033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76334526226 ↔ P 687010736033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 272332082. -/
theorem cell14_meet : iter 43 76334526226 = iter 43 687010736033 := by
  decide +kernel
/-- Cell 16 at j = 4044: u = 27811 + 4044*131072 = 530082979, B = 305327795986, arrivals 189/208. -/
theorem cell16_arrivals :
    iter 189 305327795986 = 1 ∧ iter 208 2747950163873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305327795986 ↔ P 2747950163873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 305327795986 ≠ iter k 2747950163873 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4044: u = 224419 + 4044*262144 = 1060334755, B = 610752818962, arrivals 125/220. -/
theorem cell17_arrivals :
    iter 125 610752818962 = 1 ∧ iter 220 5496775370657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610752818962 ↔ P 5496775370657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 610752818962 ≠ iter k 5496775370657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4044: u = 93347 + 4044*524288 = 2120314019, B = 1221300875026, arrivals 183/183. -/
theorem cell18_arrivals :
    iter 183 1221300875026 = 1 ∧ iter 183 10991707875233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221300875026 ↔ P 10991707875233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 47, value 272320589. -/
theorem cell18_meet : iter 47 1221300875026 = iter 47 10991707875233 := by
  decide +kernel
/-- Cell 28 at j = 4044: u = 409824419 + 4044*452984832 = 1832280485027, B = 1055393559375634, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1055393559375634 = 1 ∧ iter 234 9498542034380705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055393559375634 ↔ P 9498542034380705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 1272202117562. -/
theorem cell28_meet : iter 62 1055393559375634 = iter 62 9498542034380705 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4044: [8, 9, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1192865554 ≠ iter k 10735789985 ∧
    iter k 2385637138 ≠ iter k 21470734241 ∧
    iter k 19086208786 ≠ iter k 171775879073 ∧
    iter k 38165835538 ≠ iter k 343492519841 ∧
    iter k 305327795986 ≠ iter k 2747950163873 ∧
    iter k 610752818962 ≠ iter k 5496775370657 :=
  ⟨cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4044
