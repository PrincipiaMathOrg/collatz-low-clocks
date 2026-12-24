set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 943.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 943, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 943 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 943.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ943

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










/-- Cell 0 at j = 943: u = 0 + 943*2 = 1886, B = 1086418, arrivals 117/136. -/
theorem cell0_arrivals :
    iter 117 1086418 = 1 ∧ iter 136 9777761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086418 ↔ P 9777761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1086418 ≠ iter k 9777761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 943: u = 1 + 943*4 = 3773, B = 2173330, arrivals 80/118. -/
theorem cell1_arrivals :
    iter 80 2173330 = 1 ∧ iter 118 19559969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2173330 ↔ P 19559969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 2173330 = iter 117 19559969 := by
  decide +kernel
/-- Cell 2 at j = 943: u = 7 + 943*8 = 7551, B = 4349458, arrivals 122/122. -/
theorem cell2_arrivals :
    iter 122 4349458 = 1 ∧ iter 122 39145121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4349458 ↔ P 39145121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 37793. -/
theorem cell2_meet : iter 75 4349458 = iter 75 39145121 := by
  decide +kernel
/-- Cell 3 at j = 943: u = 11 + 943*16 = 15099, B = 8697106, arrivals 139/120. -/
theorem cell3_arrivals :
    iter 139 8697106 = 1 ∧ iter 120 78273953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8697106 ↔ P 78273953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8697106 ≠ iter k 78273953 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 943: u = 19 + 943*32 = 30195, B = 17392402, arrivals 83/83. -/
theorem cell4_arrivals :
    iter 83 17392402 = 1 ∧ iter 83 156531617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17392402 ↔ P 156531617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 38738. -/
theorem cell4_meet : iter 31 17392402 = iter 31 156531617 := by
  decide +kernel
/-- Cell 5 at j = 943: u = 3 + 943*64 = 60355, B = 34764562, arrivals 133/152. -/
theorem cell5_arrivals :
    iter 133 34764562 = 1 ∧ iter 152 312881057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34764562 ↔ P 312881057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 34764562 ≠ iter k 312881057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 943: u = 99 + 943*128 = 120803, B = 69582610, arrivals 180/142. -/
theorem cell6_arrivals :
    iter 180 69582610 = 1 ∧ iter 142 626243489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69582610 ↔ P 626243489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 179, value 2. -/
theorem cell6_meet : iter 179 69582610 = iter 179 626243489 := by
  decide +kernel
/-- Cell 7 at j = 943: u = 35 + 943*256 = 241443, B = 139071250, arrivals 135/135. -/
theorem cell7_arrivals :
    iter 135 139071250 = 1 ∧ iter 135 1251641249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139071250 ↔ P 1251641249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 31326365. -/
theorem cell7_meet : iter 18 139071250 = iter 18 1251641249 := by
  decide +kernel
/-- Cell 8 at j = 943: u = 419 + 943*512 = 483235, B = 278343442, arrivals 106/228. -/
theorem cell8_arrivals :
    iter 106 278343442 = 1 ∧ iter 228 2505090977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278343442 ↔ P 2505090977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 227, value 2. -/
theorem cell8_meet : iter 227 278343442 = iter 227 2505090977 := by
  decide +kernel
/-- Cell 9 at j = 943: u = 675 + 943*1024 = 966307, B = 556592914, arrivals 126/210. -/
theorem cell9_arrivals :
    iter 126 556592914 = 1 ∧ iter 210 5009336225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556592914 ↔ P 5009336225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 209, value 2. -/
theorem cell9_meet : iter 209 556592914 = iter 209 5009336225 := by
  decide +kernel
/-- Cell 10 at j = 943: u = 163 + 943*2048 = 1931427, B = 1112502034, arrivals 184/138. -/
theorem cell10_arrivals :
    iter 184 1112502034 = 1 ∧ iter 138 10012518305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1112502034 ↔ P 10012518305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 183, value 2. -/
theorem cell10_meet : iter 183 1112502034 = iter 183 10012518305 := by
  decide +kernel
/-- Cell 11 at j = 943: u = 1187 + 943*4096 = 3863715, B = 2225499922, arrivals 128/166. -/
theorem cell11_arrivals :
    iter 128 2225499922 = 1 ∧ iter 166 20029499297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2225499922 ↔ P 20029499297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 2225499922 = iter 165 20029499297 := by
  decide +kernel
/-- Cell 12 at j = 943: u = 7331 + 943*8192 = 7732387, B = 4453854994, arrivals 205/205. -/
theorem cell12_arrivals :
    iter 205 4453854994 = 1 ∧ iter 205 40084694945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4453854994 ↔ P 40084694945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 76356371. -/
theorem cell12_meet : iter 55 4453854994 = iter 55 40084694945 := by
  decide +kernel
/-- Cell 13 at j = 943: u = 3235 + 943*16384 = 15453347, B = 8901127954, arrivals 157/176. -/
theorem cell13_arrivals :
    iter 157 8901127954 = 1 ∧ iter 176 80110151585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8901127954 ↔ P 80110151585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8901127954 ≠ iter k 80110151585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 943: u = 11427 + 943*32768 = 30911651, B = 17805111058, arrivals 177/177. -/
theorem cell14_arrivals :
    iter 177 17805111058 = 1 ∧ iter 177 160245999521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17805111058 ↔ P 160245999521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 131, value 16373. -/
theorem cell14_meet : iter 131 17805111058 = iter 131 160245999521 := by
  decide +kernel
/-- Cell 16 at j = 943: u = 27811 + 943*131072 = 123628707, B = 71210135314, arrivals 160/217. -/
theorem cell16_arrivals :
    iter 160 71210135314 = 1 ∧ iter 217 640891217825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71210135314 ↔ P 640891217825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 71210135314 ≠ iter k 640891217825 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 943: u = 224419 + 943*262144 = 247426211, B = 142517497618, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 142517497618 = 1 ∧ iter 134 1282657478561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142517497618 ↔ P 1282657478561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 14316230. -/
theorem cell17_meet : iter 64 142517497618 = iter 64 1282657478561 := by
  decide +kernel
/-- Cell 18 at j = 943: u = 93347 + 943*524288 = 494496931, B = 284830232338, arrivals 219/219. -/
theorem cell18_arrivals :
    iter 219 284830232338 = 1 ∧ iter 219 2563472091041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284830232338 ↔ P 2563472091041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 38. -/
theorem cell18_meet : iter 204 284830232338 = iter 204 2563472091041 := by
  decide +kernel
/-- Cell 28 at j = 943: u = 409824419 + 943*452984832 = 427574520995, B = 246282924093202, arrivals 243/140. -/
theorem cell28_arrivals :
    iter 243 246282924093202 = 1 ∧ iter 140 2216546316838817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246282924093202 ↔ P 2216546316838817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 246282924093202 ≠ iter k 2216546316838817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 943: [0, 3, 5, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1086418 ≠ iter k 9777761 ∧
    iter k 8697106 ≠ iter k 78273953 ∧
    iter k 34764562 ≠ iter k 312881057 ∧
    iter k 8901127954 ≠ iter k 80110151585 ∧
    iter k 71210135314 ≠ iter k 640891217825 ∧
    iter k 246282924093202 ≠ iter k 2216546316838817 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ943
