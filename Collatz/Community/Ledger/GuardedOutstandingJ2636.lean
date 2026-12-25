set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2636.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2636, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2636 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2636.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2636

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










/-- Cell 0 at j = 2636: u = 0 + 2636*2 = 5272, B = 3036754, arrivals 142/109. -/
theorem cell0_arrivals :
    iter 142 3036754 = 1 ∧ iter 109 27330785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3036754 ↔ P 27330785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3036754 ≠ iter k 27330785 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2636: u = 1 + 2636*4 = 10545, B = 6074002, arrivals 140/132. -/
theorem cell1_arrivals :
    iter 140 6074002 = 1 ∧ iter 132 54666017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6074002 ↔ P 54666017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 6074002 = iter 139 54666017 := by
  decide +kernel
/-- Cell 2 at j = 2636: u = 7 + 2636*8 = 21095, B = 12150802, arrivals 122/76. -/
theorem cell2_arrivals :
    iter 122 12150802 = 1 ∧ iter 76 109357217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12150802 ↔ P 109357217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 12150802 = iter 121 109357217 := by
  decide +kernel
/-- Cell 3 at j = 2636: u = 11 + 2636*16 = 42187, B = 24299794, arrivals 93/93. -/
theorem cell3_arrivals :
    iter 93 24299794 = 1 ∧ iter 93 218698145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24299794 ↔ P 218698145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 43, value 2340692. -/
theorem cell3_meet : iter 43 24299794 = iter 43 218698145 := by
  decide +kernel
/-- Cell 4 at j = 2636: u = 19 + 2636*32 = 84371, B = 48597778, arrivals 146/94. -/
theorem cell4_arrivals :
    iter 146 48597778 = 1 ∧ iter 94 437380001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48597778 ↔ P 437380001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 48597778 = iter 145 437380001 := by
  decide +kernel
/-- Cell 5 at j = 2636: u = 3 + 2636*64 = 168707, B = 97175314, arrivals 179/63. -/
theorem cell5_arrivals :
    iter 179 97175314 = 1 ∧ iter 63 874577825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97175314 ↔ P 874577825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 97175314 = iter 178 874577825 := by
  decide +kernel
/-- Cell 6 at j = 2636: u = 99 + 2636*128 = 337507, B = 194404114, arrivals 134/134. -/
theorem cell6_arrivals :
    iter 134 194404114 = 1 ∧ iter 134 1749637025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194404114 ↔ P 1749637025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 12484064. -/
theorem cell6_meet : iter 42 194404114 = iter 42 1749637025 := by
  decide +kernel
/-- Cell 7 at j = 2636: u = 35 + 2636*256 = 674851, B = 388714258, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 388714258 = 1 ∧ iter 100 3498428321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388714258 ↔ P 3498428321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38915318. -/
theorem cell7_meet : iter 16 388714258 = iter 16 3498428321 := by
  decide +kernel
/-- Cell 8 at j = 2636: u = 419 + 2636*512 = 1350051, B = 777629458, arrivals 174/128. -/
theorem cell8_arrivals :
    iter 174 777629458 = 1 ∧ iter 128 6998665121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777629458 ↔ P 6998665121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 173, value 2. -/
theorem cell8_meet : iter 173 777629458 = iter 173 6998665121 := by
  decide +kernel
/-- Cell 9 at j = 2636: u = 675 + 2636*1024 = 2699939, B = 1555164946, arrivals 175/167. -/
theorem cell9_arrivals :
    iter 175 1555164946 = 1 ∧ iter 167 13996484513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1555164946 ↔ P 13996484513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1555164946 = iter 174 13996484513 := by
  decide +kernel
/-- Cell 10 at j = 2636: u = 163 + 2636*2048 = 5398691, B = 3109646098, arrivals 103/241. -/
theorem cell10_arrivals :
    iter 103 3109646098 = 1 ∧ iter 241 27986814881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3109646098 ↔ P 27986814881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 240, value 2. -/
theorem cell10_meet : iter 240 3109646098 = iter 240 27986814881 := by
  decide +kernel
/-- Cell 11 at j = 2636: u = 1187 + 2636*4096 = 10798243, B = 6219788050, arrivals 153/142. -/
theorem cell11_arrivals :
    iter 153 6219788050 = 1 ∧ iter 142 55978092449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6219788050 ↔ P 55978092449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6219788050 ≠ iter k 55978092449 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2636: u = 7331 + 2636*8192 = 21601443, B = 12442431250, arrivals 102/243. -/
theorem cell12_arrivals :
    iter 102 12442431250 = 1 ∧ iter 243 111981881249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12442431250 ↔ P 111981881249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12442431250 ≠ iter k 111981881249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2636: u = 3235 + 2636*16384 = 43191459, B = 24878280466, arrivals 144/144. -/
theorem cell13_arrivals :
    iter 144 24878280466 = 1 ∧ iter 144 223904524193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24878280466 ↔ P 223904524193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 3377573. -/
theorem cell13_meet : iter 81 24878280466 = iter 81 223904524193 := by
  decide +kernel
/-- Cell 14 at j = 2636: u = 11427 + 2636*32768 = 86387875, B = 49759416082, arrivals 245/245. -/
theorem cell14_arrivals :
    iter 245 49759416082 = 1 ∧ iter 245 447834744737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49759416082 ↔ P 447834744737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 561058328. -/
theorem cell14_meet : iter 35 49759416082 = iter 35 447834744737 := by
  decide +kernel
/-- Cell 16 at j = 2636: u = 27811 + 2636*131072 = 345533603, B = 199027355410, arrivals 109/155. -/
theorem cell16_arrivals :
    iter 109 199027355410 = 1 ∧ iter 155 1791246198689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199027355410 ↔ P 1791246198689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 199027355410 = iter 154 1791246198689 := by
  decide +kernel
/-- Cell 17 at j = 2636: u = 224419 + 2636*262144 = 691236003, B = 398151937810, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 398151937810 = 1 ∧ iter 175 3583367440289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398151937810 ↔ P 3583367440289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 87, value 844607. -/
theorem cell17_meet : iter 87 398151937810 = iter 87 3583367440289 := by
  decide +kernel
/-- Cell 18 at j = 2636: u = 93347 + 2636*524288 = 1382116515, B = 796099112722, arrivals 111/176. -/
theorem cell18_arrivals :
    iter 111 796099112722 = 1 ∧ iter 176 7164892014497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796099112722 ↔ P 7164892014497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 796099112722 ≠ iter k 7164892014497 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2636: u = 409824419 + 2636*452984832 = 1194477841571, B = 688019236744978, arrivals 319/151. -/
theorem cell28_arrivals :
    iter 319 688019236744978 = 1 ∧ iter 151 6192173130704801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 688019236744978 ↔ P 6192173130704801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 318, value 2. -/
theorem cell28_meet : iter 318 688019236744978 = iter 318 6192173130704801 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2636: [0, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3036754 ≠ iter k 27330785 ∧
    iter k 6219788050 ≠ iter k 55978092449 ∧
    iter k 12442431250 ≠ iter k 111981881249 ∧
    iter k 796099112722 ≠ iter k 7164892014497 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2636
