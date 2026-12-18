set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 268.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 268, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 268 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 268.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ268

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










/-- Cell 0 at j = 268: u = 0 + 268*2 = 536, B = 308818, arrivals 77/123. -/
theorem cell0_arrivals :
    iter 77 308818 = 1 ∧ iter 123 2779361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308818 ↔ P 2779361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 122, value 2. -/
theorem cell0_meet : iter 122 308818 = iter 122 2779361 := by
  decide +kernel
/-- Cell 1 at j = 268: u = 1 + 268*4 = 1073, B = 618130, arrivals 121/151. -/
theorem cell1_arrivals :
    iter 121 618130 = 1 ∧ iter 151 5563169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618130 ↔ P 5563169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 618130 = iter 150 5563169 := by
  decide +kernel
/-- Cell 2 at j = 268: u = 7 + 268*8 = 2151, B = 1239058, arrivals 122/106. -/
theorem cell2_arrivals :
    iter 122 1239058 = 1 ∧ iter 106 11151521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1239058 ↔ P 11151521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 1239058 = iter 121 11151521 := by
  decide +kernel
/-- Cell 3 at j = 268: u = 11 + 268*16 = 4299, B = 2476306, arrivals 96/126. -/
theorem cell3_arrivals :
    iter 96 2476306 = 1 ∧ iter 126 22286753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2476306 ↔ P 22286753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 2476306 = iter 125 22286753 := by
  decide +kernel
/-- Cell 4 at j = 268: u = 19 + 268*32 = 8595, B = 4950802, arrivals 116/97. -/
theorem cell4_arrivals :
    iter 116 4950802 = 1 ∧ iter 97 44557217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4950802 ↔ P 44557217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4950802 ≠ iter k 44557217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 268: u = 3 + 268*64 = 17155, B = 9881362, arrivals 82/144. -/
theorem cell5_arrivals :
    iter 82 9881362 = 1 ∧ iter 144 88932257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9881362 ↔ P 88932257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 9881362 = iter 143 88932257 := by
  decide +kernel
/-- Cell 6 at j = 268: u = 99 + 268*128 = 34403, B = 19816210, arrivals 221/221. -/
theorem cell6_arrivals :
    iter 221 19816210 = 1 ∧ iter 221 178345889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19816210 ↔ P 178345889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 1115921. -/
theorem cell6_meet : iter 20 19816210 = iter 20 178345889 := by
  decide +kernel
/-- Cell 7 at j = 268: u = 35 + 268*256 = 68643, B = 39538450, arrivals 241/241. -/
theorem cell7_arrivals :
    iter 241 39538450 = 1 ∧ iter 241 355846049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39538450 ↔ P 355846049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3958310. -/
theorem cell7_meet : iter 16 39538450 = iter 16 355846049 := by
  decide +kernel
/-- Cell 8 at j = 268: u = 419 + 268*512 = 137635, B = 79277842, arrivals 115/128. -/
theorem cell8_arrivals :
    iter 115 79277842 = 1 ∧ iter 128 713500577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79277842 ↔ P 713500577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 79277842 ≠ iter k 713500577 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 268: u = 675 + 268*1024 = 275107, B = 158461714, arrivals 132/102. -/
theorem cell9_arrivals :
    iter 132 158461714 = 1 ∧ iter 102 1426155425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158461714 ↔ P 1426155425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 2. -/
theorem cell9_meet : iter 131 158461714 = iter 131 1426155425 := by
  decide +kernel
/-- Cell 10 at j = 268: u = 163 + 268*2048 = 549027, B = 316239634, arrivals 87/117. -/
theorem cell10_arrivals :
    iter 87 316239634 = 1 ∧ iter 117 2846156705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316239634 ↔ P 2846156705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 116, value 2. -/
theorem cell10_meet : iter 116 316239634 = iter 116 2846156705 := by
  decide +kernel
/-- Cell 11 at j = 268: u = 1187 + 268*4096 = 1098915, B = 632975122, arrivals 85/161. -/
theorem cell11_arrivals :
    iter 85 632975122 = 1 ∧ iter 161 5696776097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632975122 ↔ P 5696776097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 160, value 2. -/
theorem cell11_meet : iter 160 632975122 = iter 160 5696776097 := by
  decide +kernel
/-- Cell 12 at j = 268: u = 7331 + 268*8192 = 2202787, B = 1268805394, arrivals 116/154. -/
theorem cell12_arrivals :
    iter 116 1268805394 = 1 ∧ iter 154 11419248545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1268805394 ↔ P 11419248545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 1268805394 = iter 153 11419248545 := by
  decide +kernel
/-- Cell 13 at j = 268: u = 3235 + 268*16384 = 4394147, B = 2531028754, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 2531028754 = 1 ∧ iter 133 22779258785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2531028754 ↔ P 22779258785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 18059465. -/
theorem cell13_meet : iter 42 2531028754 = iter 42 22779258785 := by
  decide +kernel
/-- Cell 14 at j = 268: u = 11427 + 268*32768 = 8793251, B = 5064912658, arrivals 172/153. -/
theorem cell14_arrivals :
    iter 172 5064912658 = 1 ∧ iter 153 45584213921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5064912658 ↔ P 45584213921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5064912658 ≠ iter k 45584213921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 268: u = 27811 + 268*131072 = 35155107, B = 20249341714, arrivals 193/123. -/
theorem cell16_arrivals :
    iter 193 20249341714 = 1 ∧ iter 123 182244075425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20249341714 ↔ P 182244075425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 20249341714 = iter 192 182244075425 := by
  decide +kernel
/-- Cell 17 at j = 268: u = 224419 + 268*262144 = 70479011, B = 40595910418, arrivals 148/194. -/
theorem cell17_arrivals :
    iter 148 40595910418 = 1 ∧ iter 194 365363193761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40595910418 ↔ P 365363193761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 40595910418 = iter 193 365363193761 := by
  decide +kernel
/-- Cell 18 at j = 268: u = 93347 + 268*524288 = 140602531, B = 80987057938, arrivals 225/122. -/
theorem cell18_arrivals :
    iter 225 80987057938 = 1 ∧ iter 122 728883521441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80987057938 ↔ P 728883521441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 80987057938 ≠ iter k 728883521441 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 268: u = 409824419 + 268*452984832 = 121809759395, B = 70162421411602, arrivals 227/230. -/
theorem cell28_arrivals :
    iter 227 70162421411602 = 1 ∧ iter 230 631461792704417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70162421411602 ↔ P 631461792704417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 70162421411602 ≠ iter k 631461792704417 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 268: [4, 8, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4950802 ≠ iter k 44557217 ∧
    iter k 79277842 ≠ iter k 713500577 ∧
    iter k 5064912658 ≠ iter k 45584213921 ∧
    iter k 80987057938 ≠ iter k 728883521441 ∧
    iter k 70162421411602 ≠ iter k 631461792704417 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ268
