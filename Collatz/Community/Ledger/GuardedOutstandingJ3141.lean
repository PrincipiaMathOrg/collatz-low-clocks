set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3141.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3141, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3141 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3141.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3141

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










/-- Cell 0 at j = 3141: u = 0 + 3141*2 = 6282, B = 3618514, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3618514 = 1 ∧ iter 106 32566625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3618514 ↔ P 32566625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 135848. -/
theorem cell0_meet : iter 19 3618514 = iter 19 32566625 := by
  decide +kernel
/-- Cell 1 at j = 3141: u = 1 + 3141*4 = 12565, B = 7237522, arrivals 96/134. -/
theorem cell1_arrivals :
    iter 96 7237522 = 1 ∧ iter 134 65137697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7237522 ↔ P 65137697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7237522 = iter 133 65137697 := by
  decide +kernel
/-- Cell 2 at j = 3141: u = 7 + 3141*8 = 25135, B = 14477842, arrivals 65/135. -/
theorem cell2_arrivals :
    iter 65 14477842 = 1 ∧ iter 135 130300577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14477842 ↔ P 130300577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 134, value 2. -/
theorem cell2_meet : iter 134 14477842 = iter 134 130300577 := by
  decide +kernel
/-- Cell 3 at j = 3141: u = 11 + 3141*16 = 50267, B = 28953874, arrivals 155/98. -/
theorem cell3_arrivals :
    iter 155 28953874 = 1 ∧ iter 98 260584865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28953874 ↔ P 260584865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28953874 ≠ iter k 260584865 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3141: u = 19 + 3141*32 = 100531, B = 57905938, arrivals 156/240. -/
theorem cell4_arrivals :
    iter 156 57905938 = 1 ∧ iter 240 521153441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57905938 ↔ P 521153441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 239, value 2. -/
theorem cell4_meet : iter 239 57905938 = iter 239 521153441 := by
  decide +kernel
/-- Cell 5 at j = 3141: u = 3 + 3141*64 = 201027, B = 115791634, arrivals 176/176. -/
theorem cell5_arrivals :
    iter 176 115791634 = 1 ∧ iter 176 1042124705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115791634 ↔ P 1042124705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 79315163. -/
theorem cell5_meet : iter 37 115791634 = iter 37 1042124705 := by
  decide +kernel
/-- Cell 6 at j = 3141: u = 99 + 3141*128 = 402147, B = 231636754, arrivals 139/185. -/
theorem cell6_arrivals :
    iter 139 231636754 = 1 ∧ iter 185 2084730785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231636754 ↔ P 2084730785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 231636754 = iter 184 2084730785 := by
  decide +kernel
/-- Cell 7 at j = 3141: u = 35 + 3141*256 = 804131, B = 463179538, arrivals 197/140. -/
theorem cell7_arrivals :
    iter 197 463179538 = 1 ∧ iter 140 4168615841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463179538 ↔ P 4168615841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 463179538 ≠ iter k 4168615841 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3141: u = 419 + 3141*512 = 1608611, B = 926560018, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 926560018 = 1 ∧ iter 141 8339040161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 926560018 ↔ P 8339040161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 122, value 200. -/
theorem cell8_meet : iter 122 926560018 = iter 122 8339040161 := by
  decide +kernel
/-- Cell 9 at j = 3141: u = 675 + 3141*1024 = 3217059, B = 1853026066, arrivals 142/161. -/
theorem cell9_arrivals :
    iter 142 1853026066 = 1 ∧ iter 161 16677234593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1853026066 ↔ P 16677234593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1853026066 ≠ iter k 16677234593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3141: u = 163 + 3141*2048 = 6432931, B = 3705368338, arrivals 105/170. -/
theorem cell10_arrivals :
    iter 105 3705368338 = 1 ∧ iter 170 33348315041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3705368338 ↔ P 33348315041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3705368338 ≠ iter k 33348315041 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3141: u = 1187 + 3141*4096 = 12866723, B = 7411232530, arrivals 182/171. -/
theorem cell11_arrivals :
    iter 182 7411232530 = 1 ∧ iter 171 66701092769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7411232530 ↔ P 66701092769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7411232530 ≠ iter k 66701092769 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3141: u = 7331 + 3141*8192 = 25738403, B = 14825320210, arrivals 156/156. -/
theorem cell12_arrivals :
    iter 156 14825320210 = 1 ∧ iter 156 133427881889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14825320210 ↔ P 133427881889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 90, value 35381. -/
theorem cell12_meet : iter 90 14825320210 = iter 90 133427881889 := by
  decide +kernel
/-- Cell 13 at j = 3141: u = 3235 + 3141*16384 = 51465379, B = 29644058386, arrivals 165/165. -/
theorem cell13_arrivals :
    iter 165 29644058386 = 1 ∧ iter 165 266796525473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29644058386 ↔ P 266796525473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 37, value 27854102. -/
theorem cell13_meet : iter 37 29644058386 = iter 37 266796525473 := by
  decide +kernel
/-- Cell 14 at j = 3141: u = 11427 + 3141*32768 = 102935715, B = 59290971922, arrivals 231/128. -/
theorem cell14_arrivals :
    iter 231 59290971922 = 1 ∧ iter 128 533618747297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59290971922 ↔ P 533618747297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59290971922 ≠ iter k 533618747297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3141: u = 27811 + 3141*131072 = 411724963, B = 237153578770, arrivals 187/179. -/
theorem cell16_arrivals :
    iter 187 237153578770 = 1 ∧ iter 179 2134382208929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237153578770 ↔ P 2134382208929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 186, value 2. -/
theorem cell16_meet : iter 186 237153578770 = iter 186 2134382208929 := by
  decide +kernel
/-- Cell 17 at j = 3141: u = 224419 + 3141*262144 = 823618723, B = 474404384530, arrivals 169/150. -/
theorem cell17_arrivals :
    iter 169 474404384530 = 1 ∧ iter 150 4269639460769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474404384530 ↔ P 4269639460769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 474404384530 ≠ iter k 4269639460769 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3141: u = 93347 + 3141*524288 = 1646881955, B = 948604006162, arrivals 170/384. -/
theorem cell18_arrivals :
    iter 170 948604006162 = 1 ∧ iter 384 8537436055457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 948604006162 ↔ P 8537436055457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 383, value 2. -/
theorem cell18_meet : iter 383 948604006162 = iter 383 8537436055457 := by
  decide +kernel
/-- Cell 28 at j = 3141: u = 409824419 + 3141*452984832 = 1423235181731, B = 819783464677138, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 819783464677138 = 1 ∧ iter 156 7378051182094241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819783464677138 ↔ P 7378051182094241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 102820447244. -/
theorem cell28_meet : iter 51 819783464677138 = iter 51 7378051182094241 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3141: [3, 7, 9, 10, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 28953874 ≠ iter k 260584865 ∧
    iter k 463179538 ≠ iter k 4168615841 ∧
    iter k 1853026066 ≠ iter k 16677234593 ∧
    iter k 3705368338 ≠ iter k 33348315041 ∧
    iter k 7411232530 ≠ iter k 66701092769 ∧
    iter k 59290971922 ≠ iter k 533618747297 ∧
    iter k 474404384530 ≠ iter k 4269639460769 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3141
