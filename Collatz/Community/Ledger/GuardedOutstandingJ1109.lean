set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1109.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1109, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1109 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1109.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1109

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










/-- Cell 0 at j = 1109: u = 0 + 1109*2 = 2218, B = 1277650, arrivals 141/206. -/
theorem cell0_arrivals :
    iter 141 1277650 = 1 ∧ iter 206 11498849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1277650 ↔ P 11498849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1277650 ≠ iter k 11498849 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1109: u = 1 + 1109*4 = 4437, B = 2555794, arrivals 123/142. -/
theorem cell1_arrivals :
    iter 123 2555794 = 1 ∧ iter 142 23002145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2555794 ↔ P 23002145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2555794 ≠ iter k 23002145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1109: u = 7 + 1109*8 = 8879, B = 5114386, arrivals 181/162. -/
theorem cell2_arrivals :
    iter 181 5114386 = 1 ∧ iter 162 46029473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5114386 ↔ P 46029473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5114386 ≠ iter k 46029473 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1109: u = 11 + 1109*16 = 17755, B = 10226962, arrivals 90/144. -/
theorem cell3_arrivals :
    iter 90 10226962 = 1 ∧ iter 144 92042657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10226962 ↔ P 92042657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 10226962 = iter 143 92042657 := by
  decide +kernel
/-- Cell 4 at j = 1109: u = 19 + 1109*32 = 35507, B = 20452114, arrivals 240/164. -/
theorem cell4_arrivals :
    iter 240 20452114 = 1 ∧ iter 164 184069025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20452114 ↔ P 184069025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 239, value 2. -/
theorem cell4_meet : iter 239 20452114 = iter 239 184069025 := by
  decide +kernel
/-- Cell 5 at j = 1109: u = 3 + 1109*64 = 70979, B = 40883986, arrivals 165/146. -/
theorem cell5_arrivals :
    iter 165 40883986 = 1 ∧ iter 146 367955873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40883986 ↔ P 367955873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 40883986 ≠ iter k 367955873 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1109: u = 99 + 1109*128 = 142051, B = 81821458, arrivals 93/90. -/
theorem cell6_arrivals :
    iter 93 81821458 = 1 ∧ iter 90 736393121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81821458 ↔ P 736393121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 81821458 ≠ iter k 736393121 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1109: u = 35 + 1109*256 = 283939, B = 163548946, arrivals 213/213. -/
theorem cell7_arrivals :
    iter 213 163548946 = 1 ∧ iter 213 1471940513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163548946 ↔ P 1471940513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 23393. -/
theorem cell7_meet : iter 73 163548946 = iter 73 1471940513 := by
  decide +kernel
/-- Cell 8 at j = 1109: u = 419 + 1109*512 = 568227, B = 327298834, arrivals 95/168. -/
theorem cell8_arrivals :
    iter 95 327298834 = 1 ∧ iter 168 2945689505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327298834 ↔ P 2945689505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 327298834 ≠ iter k 2945689505 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1109: u = 675 + 1109*1024 = 1136291, B = 654503698, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 654503698 = 1 ∧ iter 96 5890533281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654503698 ↔ P 5890533281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 13821527. -/
theorem cell9_meet : iter 23 654503698 = iter 23 5890533281 := by
  decide +kernel
/-- Cell 10 at j = 1109: u = 163 + 1109*2048 = 2271395, B = 1308323602, arrivals 162/132. -/
theorem cell10_arrivals :
    iter 162 1308323602 = 1 ∧ iter 132 11774912417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1308323602 ↔ P 11774912417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1308323602 = iter 161 11774912417 := by
  decide +kernel
/-- Cell 11 at j = 1109: u = 1187 + 1109*4096 = 4543651, B = 2617143058, arrivals 147/217. -/
theorem cell11_arrivals :
    iter 147 2617143058 = 1 ∧ iter 217 23554287521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2617143058 ↔ P 23554287521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 216, value 2. -/
theorem cell11_meet : iter 216 2617143058 = iter 216 23554287521 := by
  decide +kernel
/-- Cell 12 at j = 1109: u = 7331 + 1109*8192 = 9092259, B = 5237141266, arrivals 99/191. -/
theorem cell12_arrivals :
    iter 99 5237141266 = 1 ∧ iter 191 47134271393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5237141266 ↔ P 47134271393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 5237141266 = iter 190 47134271393 := by
  decide +kernel
/-- Cell 13 at j = 1109: u = 3235 + 1109*16384 = 18173091, B = 10467700498, arrivals 97/97. -/
theorem cell13_arrivals :
    iter 97 10467700498 = 1 ∧ iter 97 94209304481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10467700498 ↔ P 94209304481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 17485589. -/
theorem cell13_meet : iter 33 10467700498 = iter 33 94209304481 := by
  decide +kernel
/-- Cell 14 at j = 1109: u = 11427 + 1109*32768 = 36351139, B = 20938256146, arrivals 136/182. -/
theorem cell14_arrivals :
    iter 136 20938256146 = 1 ∧ iter 182 188444305313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20938256146 ↔ P 188444305313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 20938256146 = iter 181 188444305313 := by
  decide +kernel
/-- Cell 16 at j = 1109: u = 27811 + 1109*131072 = 145386659, B = 83742715666, arrivals 92/103. -/
theorem cell16_arrivals :
    iter 92 83742715666 = 1 ∧ iter 103 753684440993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83742715666 ↔ P 753684440993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 83742715666 ≠ iter k 753684440993 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1109: u = 224419 + 1109*262144 = 290942115, B = 167582658322, arrivals 196/242. -/
theorem cell17_arrivals :
    iter 196 167582658322 = 1 ∧ iter 242 1508243924897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167582658322 ↔ P 1508243924897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 167582658322 = iter 241 1508243924897 := by
  decide +kernel
/-- Cell 18 at j = 1109: u = 93347 + 1109*524288 = 581528739, B = 334960553746, arrivals 159/243. -/
theorem cell18_arrivals :
    iter 159 334960553746 = 1 ∧ iter 243 3014644983713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334960553746 ↔ P 3014644983713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 334960553746 = iter 242 3014644983713 := by
  decide +kernel
/-- Cell 28 at j = 1109: u = 409824419 + 1109*452984832 = 502770003107, B = 289595521789714, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 289595521789714 = 1 ∧ iter 183 2606359696107425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289595521789714 ↔ P 2606359696107425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 177, value 20. -/
theorem cell28_meet : iter 177 289595521789714 = iter 177 2606359696107425 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1109: [0, 1, 2, 5, 6, 8, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1277650 ≠ iter k 11498849 ∧
    iter k 2555794 ≠ iter k 23002145 ∧
    iter k 5114386 ≠ iter k 46029473 ∧
    iter k 40883986 ≠ iter k 367955873 ∧
    iter k 81821458 ≠ iter k 736393121 ∧
    iter k 327298834 ≠ iter k 2945689505 ∧
    iter k 83742715666 ≠ iter k 753684440993 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1109
