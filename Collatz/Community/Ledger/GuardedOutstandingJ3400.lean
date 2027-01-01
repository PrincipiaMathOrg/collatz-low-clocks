set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3400.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3400, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3400 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3400.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3400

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










/-- Cell 0 at j = 3400: u = 0 + 3400*2 = 6800, B = 3916882, arrivals 141/103. -/
theorem cell0_arrivals :
    iter 141 3916882 = 1 ∧ iter 103 35251937 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3916882 ↔ P 35251937 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 140, value 2. -/
theorem cell0_meet : iter 140 3916882 = iter 140 35251937 := by
  decide +kernel
/-- Cell 1 at j = 3400: u = 1 + 3400*4 = 13601, B = 7834258, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 7834258 = 1 ∧ iter 104 70508321 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7834258 ↔ P 70508321 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 89, value 38. -/
theorem cell1_meet : iter 89 7834258 = iter 89 70508321 := by
  decide +kernel
/-- Cell 2 at j = 3400: u = 7 + 3400*8 = 27207, B = 15671314, arrivals 124/105. -/
theorem cell2_arrivals :
    iter 124 15671314 = 1 ∧ iter 105 141041825 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15671314 ↔ P 141041825 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15671314 ≠ iter k 141041825 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3400: u = 11 + 3400*16 = 54411, B = 31340818, arrivals 209/106. -/
theorem cell3_arrivals :
    iter 209 31340818 = 1 ∧ iter 106 282067361 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31340818 ↔ P 282067361 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31340818 ≠ iter k 282067361 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3400: u = 19 + 3400*32 = 108819, B = 62679826, arrivals 107/107. -/
theorem cell4_arrivals :
    iter 107 62679826 = 1 ∧ iter 107 564118433 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62679826 ↔ P 564118433 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 85, value 533. -/
theorem cell4_meet : iter 85 62679826 = iter 85 564118433 := by
  decide +kernel
/-- Cell 5 at j = 3400: u = 3 + 3400*64 = 217603, B = 125339410, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 125339410 = 1 ∧ iter 165 1128054689 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125339410 ↔ P 1128054689 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 12073394. -/
theorem cell5_meet : iter 43 125339410 = iter 43 1128054689 := by
  decide +kernel
/-- Cell 6 at j = 3400: u = 99 + 3400*128 = 435299, B = 250732306, arrivals 109/128. -/
theorem cell6_arrivals :
    iter 109 250732306 = 1 ∧ iter 128 2256590753 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250732306 ↔ P 2256590753 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250732306 ≠ iter k 2256590753 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3400: u = 35 + 3400*256 = 870435, B = 501370642, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 501370642 = 1 ∧ iter 110 4512335777 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501370642 ↔ P 4512335777 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50193677. -/
theorem cell7_meet : iter 16 501370642 = iter 16 4512335777 := by
  decide +kernel
/-- Cell 8 at j = 3400: u = 419 + 3400*512 = 1741219, B = 1002942226, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1002942226 = 1 ∧ iter 130 9026480033 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002942226 ↔ P 9026480033 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 75305603. -/
theorem cell8_meet : iter 18 1002942226 = iter 18 9026480033 := by
  decide +kernel
/-- Cell 9 at j = 3400: u = 675 + 3400*1024 = 3482275, B = 2005790482, arrivals 215/131. -/
theorem cell9_arrivals :
    iter 215 2005790482 = 1 ∧ iter 131 18052114337 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2005790482 ↔ P 18052114337 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 214, value 2. -/
theorem cell9_meet : iter 214 2005790482 = iter 214 18052114337 := by
  decide +kernel
/-- Cell 10 at j = 3400: u = 163 + 3400*2048 = 6963363, B = 4010897170, arrivals 170/197. -/
theorem cell10_arrivals :
    iter 170 4010897170 = 1 ∧ iter 197 36098074529 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4010897170 ↔ P 36098074529 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4010897170 ≠ iter k 36098074529 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3400: u = 1187 + 3400*4096 = 13927587, B = 8022290194, arrivals 133/141. -/
theorem cell11_arrivals :
    iter 133 8022290194 = 1 ∧ iter 141 72200611745 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8022290194 ↔ P 72200611745 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 140, value 2. -/
theorem cell11_meet : iter 140 8022290194 = iter 140 72200611745 := by
  decide +kernel
/-- Cell 12 at j = 3400: u = 7331 + 3400*8192 = 27860131, B = 16047435538, arrivals 115/115. -/
theorem cell12_arrivals :
    iter 115 16047435538 = 1 ∧ iter 115 144426919841 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16047435538 ↔ P 144426919841 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 96, value 200. -/
theorem cell12_meet : iter 96 16047435538 = iter 96 144426919841 := by
  decide +kernel
/-- Cell 13 at j = 3400: u = 3235 + 3400*16384 = 55708835, B = 32088289042, arrivals 146/200. -/
theorem cell13_arrivals :
    iter 146 32088289042 = 1 ∧ iter 200 288794601377 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32088289042 ↔ P 288794601377 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 199, value 2. -/
theorem cell13_meet : iter 199 32088289042 = iter 199 288794601377 := by
  decide +kernel
/-- Cell 14 at j = 3400: u = 11427 + 3400*32768 = 111422627, B = 64179433234, arrivals 144/144. -/
theorem cell14_arrivals :
    iter 144 64179433234 = 1 ∧ iter 144 577614899105 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64179433234 ↔ P 577614899105 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 190590968. -/
theorem cell14_meet : iter 29 64179433234 = iter 29 577614899105 := by
  decide +kernel
/-- Cell 16 at j = 3400: u = 27811 + 3400*131072 = 445672611, B = 256707424018, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 256707424018 = 1 ∧ iter 203 2310366816161 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256707424018 ↔ P 2310366816161 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 60, value 137530046. -/
theorem cell16_meet : iter 60 256707424018 = iter 60 2310366816161 := by
  decide +kernel
/-- Cell 17 at j = 3400: u = 224419 + 3400*262144 = 891514019, B = 513512075026, arrivals 204/177. -/
theorem cell17_arrivals :
    iter 204 513512075026 = 1 ∧ iter 177 4621608675233 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513512075026 ↔ P 4621608675233 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 513512075026 ≠ iter k 4621608675233 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3400: u = 93347 + 3400*524288 = 1782672547, B = 1026819387154, arrivals 178/178. -/
theorem cell18_arrivals :
    iter 178 1026819387154 = 1 ∧ iter 178 9241374484385 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026819387154 ↔ P 9241374484385 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 39, value 80401529. -/
theorem cell18_meet : iter 39 1026819387154 = iter 39 9241374484385 := by
  decide +kernel
/-- Cell 28 at j = 3400: u = 409824419 + 3400*452984832 = 1540558253219, B = 887361553854226, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 887361553854226 = 1 ∧ iter 210 7986253984688033 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 887361553854226 ↔ P 7986253984688033 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 277927067036. -/
theorem cell28_meet : iter 37 887361553854226 = iter 37 7986253984688033 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3400: [2, 3, 6, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15671314 ≠ iter k 141041825 ∧
    iter k 31340818 ≠ iter k 282067361 ∧
    iter k 250732306 ≠ iter k 2256590753 ∧
    iter k 4010897170 ≠ iter k 36098074529 ∧
    iter k 513512075026 ≠ iter k 4621608675233 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3400
