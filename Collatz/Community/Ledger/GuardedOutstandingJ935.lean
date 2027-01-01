set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 935.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 935, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 935 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 935.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ935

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










/-- Cell 0 at j = 935: u = 0 + 935*2 = 1870, B = 1077202, arrivals 136/79. -/
theorem cell0_arrivals :
    iter 136 1077202 = 1 ∧ iter 79 9694817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077202 ↔ P 9694817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1077202 ≠ iter k 9694817 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 935: u = 1 + 935*4 = 3741, B = 2154898, arrivals 72/80. -/
theorem cell1_arrivals :
    iter 72 2154898 = 1 ∧ iter 80 19394081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2154898 ↔ P 19394081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 2. -/
theorem cell1_meet : iter 79 2154898 = iter 79 19394081 := by
  decide +kernel
/-- Cell 2 at j = 935: u = 7 + 935*8 = 7487, B = 4312594, arrivals 157/157. -/
theorem cell2_arrivals :
    iter 157 4312594 = 1 ∧ iter 157 38813345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4312594 ↔ P 38813345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 31, value 778025. -/
theorem cell2_meet : iter 31 4312594 = iter 31 38813345 := by
  decide +kernel
/-- Cell 3 at j = 935: u = 11 + 935*16 = 14971, B = 8623378, arrivals 74/112. -/
theorem cell3_arrivals :
    iter 74 8623378 = 1 ∧ iter 112 77610401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8623378 ↔ P 77610401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 8623378 = iter 111 77610401 := by
  decide +kernel
/-- Cell 4 at j = 935: u = 19 + 935*32 = 29939, B = 17244946, arrivals 121/140. -/
theorem cell4_arrivals :
    iter 121 17244946 = 1 ∧ iter 140 155204513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17244946 ↔ P 155204513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17244946 ≠ iter k 155204513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 935: u = 3 + 935*64 = 59843, B = 34469650, arrivals 114/87. -/
theorem cell5_arrivals :
    iter 114 34469650 = 1 ∧ iter 87 310226849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34469650 ↔ P 310226849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34469650 ≠ iter k 310226849 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 935: u = 99 + 935*128 = 119779, B = 68992786, arrivals 153/161. -/
theorem cell6_arrivals :
    iter 153 68992786 = 1 ∧ iter 161 620935073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68992786 ↔ P 620935073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 160, value 2. -/
theorem cell6_meet : iter 160 68992786 = iter 160 620935073 := by
  decide +kernel
/-- Cell 7 at j = 935: u = 35 + 935*256 = 239395, B = 137891602, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 137891602 = 1 ∧ iter 162 1241024417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137891602 ↔ P 1241024417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 156, value 20. -/
theorem cell7_meet : iter 156 137891602 = iter 156 1241024417 := by
  decide +kernel
/-- Cell 8 at j = 935: u = 419 + 935*512 = 479139, B = 275984146, arrivals 163/125. -/
theorem cell8_arrivals :
    iter 163 275984146 = 1 ∧ iter 125 2483857313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275984146 ↔ P 2483857313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 275984146 = iter 162 2483857313 := by
  decide +kernel
/-- Cell 9 at j = 935: u = 675 + 935*1024 = 958115, B = 551874322, arrivals 91/183. -/
theorem cell9_arrivals :
    iter 91 551874322 = 1 ∧ iter 183 4966868897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551874322 ↔ P 4966868897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 551874322 = iter 182 4966868897 := by
  decide +kernel
/-- Cell 10 at j = 935: u = 163 + 935*2048 = 1915043, B = 1103064850, arrivals 146/141. -/
theorem cell10_arrivals :
    iter 146 1103064850 = 1 ∧ iter 141 9927583649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103064850 ↔ P 9927583649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1103064850 ≠ iter k 9927583649 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 935: u = 1187 + 935*4096 = 3830947, B = 2206625554, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 2206625554 = 1 ∧ iter 158 19859629985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2206625554 ↔ P 19859629985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 13105847. -/
theorem cell11_meet : iter 28 2206625554 = iter 28 19859629985 := by
  decide +kernel
/-- Cell 12 at j = 935: u = 7331 + 935*8192 = 7666851, B = 4416106258, arrivals 167/243. -/
theorem cell12_arrivals :
    iter 167 4416106258 = 1 ∧ iter 243 39744956321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4416106258 ↔ P 39744956321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 242, value 2. -/
theorem cell12_meet : iter 242 4416106258 = iter 242 39744956321 := by
  decide +kernel
/-- Cell 13 at j = 935: u = 3235 + 935*16384 = 15322275, B = 8825630482, arrivals 206/122. -/
theorem cell13_arrivals :
    iter 206 8825630482 = 1 ∧ iter 122 79430674337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8825630482 ↔ P 79430674337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 8825630482 = iter 205 79430674337 := by
  decide +kernel
/-- Cell 14 at j = 935: u = 11427 + 935*32768 = 30649507, B = 17654116114, arrivals 215/161. -/
theorem cell14_arrivals :
    iter 215 17654116114 = 1 ∧ iter 161 158887045025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17654116114 ↔ P 158887045025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 17654116114 = iter 214 158887045025 := by
  decide +kernel
/-- Cell 16 at j = 935: u = 27811 + 935*131072 = 122580131, B = 70606155538, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 70606155538 = 1 ∧ iter 125 635455399841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70606155538 ↔ P 635455399841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 104838068. -/
theorem cell16_meet : iter 30 70606155538 = iter 30 635455399841 := by
  decide +kernel
/-- Cell 17 at j = 935: u = 224419 + 935*262144 = 245329059, B = 141309538066, arrivals 172/164. -/
theorem cell17_arrivals :
    iter 172 141309538066 = 1 ∧ iter 164 1271785842593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141309538066 ↔ P 1271785842593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 141309538066 = iter 171 1271785842593 := by
  decide +kernel
/-- Cell 18 at j = 935: u = 93347 + 935*524288 = 490302627, B = 282414313234, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 282414313234 = 1 ∧ iter 149 2541728819105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282414313234 ↔ P 2541728819105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 104, value 29990. -/
theorem cell18_meet : iter 104 282414313234 = iter 104 2541728819105 := by
  decide +kernel
/-- Cell 28 at j = 935: u = 409824419 + 935*452984832 = 423950642339, B = 244195569987346, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 244195569987346 = 1 ∧ iter 254 2197760129886113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244195569987346 ↔ P 2197760129886113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 152, value 6322355. -/
theorem cell28_meet : iter 152 244195569987346 = iter 152 2197760129886113 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 935: [0, 4, 5, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1077202 ≠ iter k 9694817 ∧
    iter k 17244946 ≠ iter k 155204513 ∧
    iter k 34469650 ≠ iter k 310226849 ∧
    iter k 1103064850 ≠ iter k 9927583649 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ935
