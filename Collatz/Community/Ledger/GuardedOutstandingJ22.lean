set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 22.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 22, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 22 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 22.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ22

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









/-- Cell 0 at j = 22: u = 0 + 22*2 = 44, B = 25426, arrivals 72/129. -/
theorem cell0_arrivals :
    iter 72 25426 = 1 ∧ iter 129 228833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25426 ↔ P 228833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 25426 ≠ iter k 228833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 22: u = 1 + 22*4 = 89, B = 51346, arrivals 38/38. -/
theorem cell1_arrivals :
    iter 38 51346 = 1 ∧ iter 38 462113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51346 ↔ P 462113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 16, value 5141. -/
theorem cell1_meet : iter 16 51346 = iter 16 462113 := by
  decide +kernel
/-- Cell 2 at j = 22: u = 7 + 22*8 = 183, B = 105490, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 105490 = 1 ∧ iter 85 949409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105490 ↔ P 949409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 56, value 911. -/
theorem cell2_meet : iter 56 105490 = iter 56 949409 := by
  decide +kernel
/-- Cell 3 at j = 22: u = 11 + 22*16 = 363, B = 209170, arrivals 75/140. -/
theorem cell3_arrivals :
    iter 75 209170 = 1 ∧ iter 140 1882529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209170 ↔ P 1882529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 209170 ≠ iter k 1882529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 22: u = 19 + 22*32 = 723, B = 416530, arrivals 49/79. -/
theorem cell4_arrivals :
    iter 49 416530 = 1 ∧ iter 79 3748769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416530 ↔ P 3748769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 78, value 2. -/
theorem cell4_meet : iter 78 416530 = iter 78 3748769 := by
  decide +kernel
/-- Cell 5 at j = 22: u = 3 + 22*64 = 1411, B = 812818, arrivals 134/96. -/
theorem cell5_arrivals :
    iter 134 812818 = 1 ∧ iter 96 7315361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 812818 ↔ P 7315361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 812818 = iter 133 7315361 := by
  decide +kernel
/-- Cell 6 at j = 22: u = 99 + 22*128 = 2915, B = 1679122, arrivals 105/97. -/
theorem cell6_arrivals :
    iter 105 1679122 = 1 ∧ iter 97 15112097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1679122 ↔ P 15112097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 104, value 2. -/
theorem cell6_meet : iter 104 1679122 = iter 104 15112097 := by
  decide +kernel
/-- Cell 7 at j = 22: u = 35 + 22*256 = 5667, B = 3264274, arrivals 79/136. -/
theorem cell7_arrivals :
    iter 79 3264274 = 1 ∧ iter 136 29378465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3264274 ↔ P 29378465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 3264274 ≠ iter k 29378465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 22: u = 419 + 22*512 = 11683, B = 6729490, arrivals 159/159. -/
theorem cell8_arrivals :
    iter 159 6729490 = 1 ∧ iter 159 60565409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6729490 ↔ P 60565409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 70, value 69302. -/
theorem cell8_meet : iter 70 6729490 = iter 70 60565409 := by
  decide +kernel
/-- Cell 9 at j = 22: u = 675 + 22*1024 = 23203, B = 13365010, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 13365010 = 1 ∧ iter 127 120285089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13365010 ↔ P 120285089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 53, value 101837. -/
theorem cell9_meet : iter 53 13365010 = iter 53 120285089 := by
  decide +kernel
/-- Cell 10 at j = 22: u = 163 + 22*2048 = 45219, B = 26046226, arrivals 139/177. -/
theorem cell10_arrivals :
    iter 139 26046226 = 1 ∧ iter 177 234416033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26046226 ↔ P 234416033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 26046226 = iter 176 234416033 := by
  decide +kernel
/-- Cell 11 at j = 22: u = 1187 + 22*4096 = 91299, B = 52588306, arrivals 67/113. -/
theorem cell11_arrivals :
    iter 67 52588306 = 1 ∧ iter 113 473294753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52588306 ↔ P 473294753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 112, value 2. -/
theorem cell11_meet : iter 112 52588306 = iter 112 473294753 := by
  decide +kernel
/-- Cell 12 at j = 22: u = 7331 + 22*8192 = 187555, B = 108031762, arrivals 79/79. -/
theorem cell12_arrivals :
    iter 79 108031762 = 1 ∧ iter 79 972285857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108031762 ↔ P 972285857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 8030. -/
theorem cell12_meet : iter 47 108031762 = iter 47 972285857 := by
  decide +kernel
/-- Cell 13 at j = 22: u = 3235 + 22*16384 = 363683, B = 209481490, arrivals 150/104. -/
theorem cell13_arrivals :
    iter 150 209481490 = 1 ∧ iter 104 1885333409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209481490 ↔ P 1885333409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 149, value 2. -/
theorem cell13_meet : iter 149 209481490 = iter 149 1885333409 := by
  decide +kernel
/-- Cell 14 at j = 22: u = 11427 + 22*32768 = 732323, B = 421818130, arrivals 162/135. -/
theorem cell14_arrivals :
    iter 162 421818130 = 1 ∧ iter 135 3796363169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421818130 ↔ P 3796363169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 421818130 ≠ iter k 3796363169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 22: u = 27811 + 22*131072 = 2911395, B = 1676963602, arrivals 107/145. -/
theorem cell16_arrivals :
    iter 107 1676963602 = 1 ∧ iter 145 15092672417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1676963602 ↔ P 15092672417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 144, value 2. -/
theorem cell16_meet : iter 144 1676963602 = iter 144 15092672417 := by
  decide +kernel
/-- Cell 17 at j = 22: u = 224419 + 22*262144 = 5991587, B = 3451154194, arrivals 165/168. -/
theorem cell17_arrivals :
    iter 165 3451154194 = 1 ∧ iter 168 31060387745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3451154194 ↔ P 31060387745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 3451154194 ≠ iter k 31060387745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 22: u = 93347 + 22*524288 = 11627683, B = 6697545490, arrivals 109/109. -/
theorem cell18_arrivals :
    iter 109 6697545490 = 1 ∧ iter 109 60277909409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6697545490 ↔ P 60277909409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 1991189. -/
theorem cell18_meet : iter 45 6697545490 = iter 45 60277909409 := by
  decide +kernel
/-- Cell 28 at j = 22: u = 409824419 + 22*452984832 = 10375490723, B = 5976282656530, arrivals 114/206. -/
theorem cell28_arrivals :
    iter 114 5976282656530 = 1 ∧ iter 206 53786543908769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5976282656530 ↔ P 53786543908769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 205, value 2. -/
theorem cell28_meet : iter 205 5976282656530 = iter 205 53786543908769 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 22: [0, 3, 7, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 25426 ≠ iter k 228833 ∧
    iter k 209170 ≠ iter k 1882529 ∧
    iter k 3264274 ≠ iter k 29378465 ∧
    iter k 421818130 ≠ iter k 3796363169 ∧
    iter k 3451154194 ≠ iter k 31060387745 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell7_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ22
