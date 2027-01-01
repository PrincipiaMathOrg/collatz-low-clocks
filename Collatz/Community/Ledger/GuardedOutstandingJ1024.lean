set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1024.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1024, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1024 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1024.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1024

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










/-- Cell 0 at j = 1024: u = 0 + 1024*2 = 2048, B = 1179730, arrivals 87/198. -/
theorem cell0_arrivals :
    iter 87 1179730 = 1 ∧ iter 198 10617569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179730 ↔ P 10617569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1179730 ≠ iter k 10617569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1024: u = 1 + 1024*4 = 4097, B = 2359954, arrivals 191/191. -/
theorem cell1_arrivals :
    iter 191 2359954 = 1 ∧ iter 191 21239585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2359954 ↔ P 21239585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 7796. -/
theorem cell1_meet : iter 97 2359954 = iter 97 21239585 := by
  decide +kernel
/-- Cell 2 at j = 1024: u = 7 + 1024*8 = 8199, B = 4722706, arrivals 70/100. -/
theorem cell2_arrivals :
    iter 70 4722706 = 1 ∧ iter 100 42504353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4722706 ↔ P 42504353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 99, value 2. -/
theorem cell2_meet : iter 99 4722706 = iter 99 42504353 := by
  decide +kernel
/-- Cell 3 at j = 1024: u = 11 + 1024*16 = 16395, B = 9443602, arrivals 90/90. -/
theorem cell3_arrivals :
    iter 90 9443602 = 1 ∧ iter 90 84992417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9443602 ↔ P 84992417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 1424. -/
theorem cell3_meet : iter 65 9443602 = iter 65 84992417 := by
  decide +kernel
/-- Cell 4 at j = 1024: u = 19 + 1024*32 = 32787, B = 18885394, arrivals 194/170. -/
theorem cell4_arrivals :
    iter 194 18885394 = 1 ∧ iter 170 169968545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18885394 ↔ P 169968545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 18885394 = iter 193 169968545 := by
  decide +kernel
/-- Cell 5 at j = 1024: u = 3 + 1024*64 = 65539, B = 37750546, arrivals 176/92. -/
theorem cell5_arrivals :
    iter 176 37750546 = 1 ∧ iter 92 339754913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37750546 ↔ P 339754913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 37750546 = iter 175 339754913 := by
  decide +kernel
/-- Cell 6 at j = 1024: u = 99 + 1024*128 = 131171, B = 75554578, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 75554578 = 1 ∧ iter 112 679991201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75554578 ↔ P 679991201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 67, value 25616. -/
theorem cell6_meet : iter 67 75554578 = iter 67 679991201 := by
  decide +kernel
/-- Cell 7 at j = 1024: u = 35 + 1024*256 = 262179, B = 151015186, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 151015186 = 1 ∧ iter 151 1359136673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151015186 ↔ P 1359136673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15118571. -/
theorem cell7_meet : iter 16 151015186 = iter 16 1359136673 := by
  decide +kernel
/-- Cell 8 at j = 1024: u = 419 + 1024*512 = 524707, B = 302231314, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 302231314 = 1 ∧ iter 76 2720081825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302231314 ↔ P 2720081825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 22692944. -/
theorem cell8_meet : iter 18 302231314 = iter 18 2720081825 := by
  decide +kernel
/-- Cell 9 at j = 1024: u = 675 + 1024*1024 = 1049251, B = 604368658, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 604368658 = 1 ∧ iter 96 5439317921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604368658 ↔ P 5439317921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 47, value 44921. -/
theorem cell9_meet : iter 47 604368658 = iter 47 5439317921 := by
  decide +kernel
/-- Cell 10 at j = 1024: u = 163 + 1024*2048 = 2097315, B = 1208053522, arrivals 78/162. -/
theorem cell10_arrivals :
    iter 78 1208053522 = 1 ∧ iter 162 10872481697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208053522 ↔ P 10872481697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1208053522 = iter 161 10872481697 := by
  decide +kernel
/-- Cell 11 at j = 1024: u = 1187 + 1024*4096 = 4195491, B = 2416602898, arrivals 128/201. -/
theorem cell11_arrivals :
    iter 128 2416602898 = 1 ∧ iter 201 21749426081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2416602898 ↔ P 21749426081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2416602898 ≠ iter k 21749426081 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1024: u = 7331 + 1024*8192 = 8395939, B = 4836060946, arrivals 240/183. -/
theorem cell12_arrivals :
    iter 240 4836060946 = 1 ∧ iter 183 43524548513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4836060946 ↔ P 43524548513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4836060946 ≠ iter k 43524548513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1024: u = 3235 + 1024*16384 = 16780451, B = 9665539858, arrivals 165/176. -/
theorem cell13_arrivals :
    iter 165 9665539858 = 1 ∧ iter 176 86989858721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9665539858 ↔ P 86989858721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9665539858 ≠ iter k 86989858721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1024: u = 11427 + 1024*32768 = 33565859, B = 19333934866, arrivals 204/180. -/
theorem cell14_arrivals :
    iter 204 19333934866 = 1 ∧ iter 180 174005413793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19333934866 ↔ P 174005413793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 19333934866 = iter 203 174005413793 := by
  decide +kernel
/-- Cell 16 at j = 1024: u = 27811 + 1024*131072 = 134245539, B = 77325430546, arrivals 122/214. -/
theorem cell16_arrivals :
    iter 122 77325430546 = 1 ∧ iter 214 695928874913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77325430546 ↔ P 695928874913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 213, value 2. -/
theorem cell16_meet : iter 213 77325430546 = iter 213 695928874913 := by
  decide +kernel
/-- Cell 17 at j = 1024: u = 224419 + 1024*262144 = 268659875, B = 154748088082, arrivals 161/283. -/
theorem cell17_arrivals :
    iter 161 154748088082 = 1 ∧ iter 283 1392732792737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154748088082 ↔ P 1392732792737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 282, value 2. -/
theorem cell17_meet : iter 282 154748088082 = iter 282 1392732792737 := by
  decide +kernel
/-- Cell 18 at j = 1024: u = 93347 + 1024*524288 = 536964259, B = 309291413266, arrivals 246/189. -/
theorem cell18_arrivals :
    iter 246 309291413266 = 1 ∧ iter 189 2783622719393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309291413266 ↔ P 2783622719393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 309291413266 ≠ iter k 2783622719393 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1024: u = 409824419 + 1024*452984832 = 464266292387, B = 267417384414994, arrivals 259/221. -/
theorem cell28_arrivals :
    iter 259 267417384414994 = 1 ∧ iter 221 2406756459734945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267417384414994 ↔ P 2406756459734945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 267417384414994 = iter 258 2406756459734945 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1024: [0, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1179730 ≠ iter k 10617569 ∧
    iter k 2416602898 ≠ iter k 21749426081 ∧
    iter k 4836060946 ≠ iter k 43524548513 ∧
    iter k 9665539858 ≠ iter k 86989858721 ∧
    iter k 309291413266 ≠ iter k 2783622719393 :=
  ⟨cell0_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1024
