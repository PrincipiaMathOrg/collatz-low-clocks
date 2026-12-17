set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 271.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 271, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 271 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 271.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ271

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










/-- Cell 0 at j = 271: u = 0 + 271*2 = 542, B = 312274, arrivals 85/88. -/
theorem cell0_arrivals :
    iter 85 312274 = 1 ∧ iter 88 2810465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312274 ↔ P 2810465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 312274 ≠ iter k 2810465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 271: u = 1 + 271*4 = 1085, B = 625042, arrivals 75/113. -/
theorem cell1_arrivals :
    iter 75 625042 = 1 ∧ iter 113 5625377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625042 ↔ P 5625377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 625042 = iter 112 5625377 := by
  decide +kernel
/-- Cell 2 at j = 271: u = 7 + 271*8 = 2175, B = 1252882, arrivals 76/122. -/
theorem cell2_arrivals :
    iter 76 1252882 = 1 ∧ iter 122 11275937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252882 ↔ P 11275937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 1252882 = iter 121 11275937 := by
  decide +kernel
/-- Cell 3 at j = 271: u = 11 + 271*16 = 4347, B = 2503954, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 2503954 = 1 ∧ iter 134 22535585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2503954 ↔ P 22535585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 178463. -/
theorem cell3_meet : iter 26 2503954 = iter 26 22535585 := by
  decide +kernel
/-- Cell 4 at j = 271: u = 19 + 271*32 = 8691, B = 5006098, arrivals 59/92. -/
theorem cell4_arrivals :
    iter 59 5006098 = 1 ∧ iter 92 45054881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5006098 ↔ P 45054881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5006098 ≠ iter k 45054881 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 271: u = 3 + 271*64 = 17347, B = 9991954, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 9991954 = 1 ∧ iter 98 89927585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9991954 ↔ P 89927585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 60, value 48179. -/
theorem cell5_meet : iter 60 9991954 = iter 60 89927585 := by
  decide +kernel
/-- Cell 6 at j = 271: u = 99 + 271*128 = 34787, B = 20037394, arrivals 194/183. -/
theorem cell6_arrivals :
    iter 194 20037394 = 1 ∧ iter 183 180336545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20037394 ↔ P 180336545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 20037394 ≠ iter k 180336545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 271: u = 35 + 271*256 = 69411, B = 39980818, arrivals 111/111. -/
theorem cell7_arrivals :
    iter 111 39980818 = 1 ∧ iter 111 359827361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39980818 ↔ P 359827361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 9005843. -/
theorem cell7_meet : iter 18 39980818 = iter 18 359827361 := by
  decide +kernel
/-- Cell 8 at j = 271: u = 419 + 271*512 = 139171, B = 80162578, arrivals 112/166. -/
theorem cell8_arrivals :
    iter 112 80162578 = 1 ∧ iter 166 721463201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80162578 ↔ P 721463201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 80162578 = iter 165 721463201 := by
  decide +kernel
/-- Cell 9 at j = 271: u = 675 + 271*1024 = 278179, B = 160231186, arrivals 129/113. -/
theorem cell9_arrivals :
    iter 129 160231186 = 1 ∧ iter 113 1442080673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160231186 ↔ P 1442080673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 2. -/
theorem cell9_meet : iter 128 160231186 = iter 128 1442080673 := by
  decide +kernel
/-- Cell 10 at j = 271: u = 163 + 271*2048 = 555171, B = 319778578, arrivals 114/152. -/
theorem cell10_arrivals :
    iter 114 319778578 = 1 ∧ iter 152 2878007201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319778578 ↔ P 2878007201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 319778578 = iter 151 2878007201 := by
  decide +kernel
/-- Cell 11 at j = 271: u = 1187 + 271*4096 = 1111203, B = 640053010, arrivals 188/131. -/
theorem cell11_arrivals :
    iter 188 640053010 = 1 ∧ iter 131 5760477089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 640053010 ↔ P 5760477089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 640053010 ≠ iter k 5760477089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 271: u = 7331 + 271*8192 = 2227363, B = 1282961170, arrivals 132/189. -/
theorem cell12_arrivals :
    iter 132 1282961170 = 1 ∧ iter 189 11546650529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1282961170 ↔ P 11546650529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1282961170 ≠ iter k 11546650529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 271: u = 3235 + 271*16384 = 4443299, B = 2559340306, arrivals 117/217. -/
theorem cell13_arrivals :
    iter 117 2559340306 = 1 ∧ iter 217 23034062753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2559340306 ↔ P 23034062753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 2559340306 = iter 216 23034062753 := by
  decide +kernel
/-- Cell 14 at j = 271: u = 11427 + 271*32768 = 8891555, B = 5121535762, arrivals 134/126. -/
theorem cell14_arrivals :
    iter 134 5121535762 = 1 ∧ iter 126 46093821857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5121535762 ↔ P 46093821857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 2. -/
theorem cell14_meet : iter 133 5121535762 = iter 133 46093821857 := by
  decide +kernel
/-- Cell 16 at j = 271: u = 27811 + 271*131072 = 35548323, B = 20475834130, arrivals 155/231. -/
theorem cell16_arrivals :
    iter 155 20475834130 = 1 ∧ iter 231 184282507169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20475834130 ↔ P 184282507169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 20475834130 = iter 230 184282507169 := by
  decide +kernel
/-- Cell 17 at j = 271: u = 224419 + 271*262144 = 71265443, B = 41048895250, arrivals 129/121. -/
theorem cell17_arrivals :
    iter 129 41048895250 = 1 ∧ iter 121 369440057249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41048895250 ↔ P 369440057249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 128, value 2. -/
theorem cell17_meet : iter 128 41048895250 = iter 128 369440057249 := by
  decide +kernel
/-- Cell 18 at j = 271: u = 93347 + 271*524288 = 142175395, B = 81893027602, arrivals 195/160. -/
theorem cell18_arrivals :
    iter 195 81893027602 = 1 ∧ iter 160 737037248417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81893027602 ↔ P 737037248417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 81893027602 ≠ iter k 737037248417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 271: u = 409824419 + 271*452984832 = 123168713891, B = 70945179201298, arrivals 181/265. -/
theorem cell28_arrivals :
    iter 181 70945179201298 = 1 ∧ iter 265 638506612811681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70945179201298 ↔ P 638506612811681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 264, value 2. -/
theorem cell28_meet : iter 264 70945179201298 = iter 264 638506612811681 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 271: [0, 4, 6, 11, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 312274 ≠ iter k 2810465 ∧
    iter k 5006098 ≠ iter k 45054881 ∧
    iter k 20037394 ≠ iter k 180336545 ∧
    iter k 640053010 ≠ iter k 5760477089 ∧
    iter k 1282961170 ≠ iter k 11546650529 ∧
    iter k 81893027602 ≠ iter k 737037248417 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ271
