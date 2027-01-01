set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1106.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1106, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1106 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1106.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1106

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










/-- Cell 0 at j = 1106: u = 0 + 1106*2 = 2212, B = 1274194, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 1274194 = 1 ∧ iter 133 11467745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1274194 ↔ P 11467745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 59, value 4097. -/
theorem cell0_meet : iter 59 1274194 = iter 59 11467745 := by
  decide +kernel
/-- Cell 1 at j = 1106: u = 1 + 1106*4 = 4425, B = 2548882, arrivals 115/61. -/
theorem cell1_arrivals :
    iter 115 2548882 = 1 ∧ iter 61 22939937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2548882 ↔ P 22939937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 114, value 2. -/
theorem cell1_meet : iter 114 2548882 = iter 114 22939937 := by
  decide +kernel
/-- Cell 2 at j = 1106: u = 7 + 1106*8 = 8855, B = 5100562, arrivals 86/135. -/
theorem cell2_arrivals :
    iter 86 5100562 = 1 ∧ iter 135 45905057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5100562 ↔ P 45905057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5100562 ≠ iter k 45905057 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1106: u = 11 + 1106*16 = 17707, B = 10199314, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 10199314 = 1 ∧ iter 125 91793825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10199314 ↔ P 91793825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 89, value 1316. -/
theorem cell3_meet : iter 89 10199314 = iter 89 91793825 := by
  decide +kernel
/-- Cell 4 at j = 1106: u = 19 + 1106*32 = 35411, B = 20396818, arrivals 126/64. -/
theorem cell4_arrivals :
    iter 126 20396818 = 1 ∧ iter 64 183571361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20396818 ↔ P 183571361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 20396818 = iter 125 183571361 := by
  decide +kernel
/-- Cell 5 at j = 1106: u = 3 + 1106*64 = 70787, B = 40773394, arrivals 138/146. -/
theorem cell5_arrivals :
    iter 138 40773394 = 1 ∧ iter 146 366960545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40773394 ↔ P 366960545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 40773394 = iter 145 366960545 := by
  decide +kernel
/-- Cell 6 at j = 1106: u = 99 + 1106*128 = 141667, B = 81600274, arrivals 250/101. -/
theorem cell6_arrivals :
    iter 250 81600274 = 1 ∧ iter 101 734402465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81600274 ↔ P 734402465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 81600274 ≠ iter k 734402465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1106: u = 35 + 1106*256 = 283171, B = 163106578, arrivals 102/67. -/
theorem cell7_arrivals :
    iter 102 163106578 = 1 ∧ iter 67 1467959201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163106578 ↔ P 1467959201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 163106578 ≠ iter k 1467959201 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1106: u = 419 + 1106*512 = 566691, B = 326414098, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 326414098 = 1 ∧ iter 141 2937726881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326414098 ↔ P 2937726881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 55144577. -/
theorem cell8_meet : iter 20 326414098 = iter 20 2937726881 := by
  decide +kernel
/-- Cell 9 at j = 1106: u = 675 + 1106*1024 = 1133219, B = 652734226, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 652734226 = 1 ∧ iter 104 5874608033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652734226 ↔ P 5874608033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 235515296. -/
theorem cell9_meet : iter 30 652734226 = iter 30 5874608033 := by
  decide +kernel
/-- Cell 10 at j = 1106: u = 163 + 1106*2048 = 2265251, B = 1304784658, arrivals 143/143. -/
theorem cell10_arrivals :
    iter 143 1304784658 = 1 ∧ iter 143 11743061921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1304784658 ↔ P 11743061921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 69, value 4097. -/
theorem cell10_meet : iter 69 1304784658 = iter 69 11743061921 := by
  decide +kernel
/-- Cell 11 at j = 1106: u = 1187 + 1106*4096 = 4531363, B = 2610065170, arrivals 98/209. -/
theorem cell11_arrivals :
    iter 98 2610065170 = 1 ∧ iter 209 23490586529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2610065170 ↔ P 23490586529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2610065170 ≠ iter k 23490586529 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1106: u = 7331 + 1106*8192 = 9067683, B = 5222985490, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 5222985490 = 1 ∧ iter 134 47006869409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5222985490 ↔ P 47006869409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 80, value 52526. -/
theorem cell12_meet : iter 80 5222985490 = iter 80 47006869409 := by
  decide +kernel
/-- Cell 13 at j = 1106: u = 3235 + 1106*16384 = 18123939, B = 10439388946, arrivals 257/173. -/
theorem cell13_arrivals :
    iter 257 10439388946 = 1 ∧ iter 173 93954500513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10439388946 ↔ P 93954500513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 10439388946 = iter 256 93954500513 := by
  decide +kernel
/-- Cell 14 at j = 1106: u = 11427 + 1106*32768 = 36252835, B = 20881633042, arrivals 109/174. -/
theorem cell14_arrivals :
    iter 109 20881633042 = 1 ∧ iter 174 187934697377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20881633042 ↔ P 187934697377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20881633042 ≠ iter k 187934697377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1106: u = 27811 + 1106*131072 = 144993443, B = 83516223250, arrivals 241/241. -/
theorem cell16_arrivals :
    iter 241 83516223250 = 1 ∧ iter 241 751646009249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83516223250 ↔ P 751646009249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 156946754. -/
theorem cell16_meet : iter 36 83516223250 = iter 36 751646009249 := by
  decide +kernel
/-- Cell 17 at j = 1106: u = 224419 + 1106*262144 = 290155683, B = 167129673490, arrivals 123/158. -/
theorem cell17_arrivals :
    iter 123 167129673490 = 1 ∧ iter 158 1504167061409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167129673490 ↔ P 1504167061409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 167129673490 ≠ iter k 1504167061409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1106: u = 93347 + 1106*524288 = 579955875, B = 334054584082, arrivals 216/140. -/
theorem cell18_arrivals :
    iter 216 334054584082 = 1 ∧ iter 140 3006491256737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334054584082 ↔ P 3006491256737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 334054584082 = iter 215 3006491256737 := by
  decide +kernel
/-- Cell 28 at j = 1106: u = 409824419 + 1106*452984832 = 501411048611, B = 288812764000018, arrivals 145/194. -/
theorem cell28_arrivals :
    iter 145 288812764000018 = 1 ∧ iter 194 2599314876000161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288812764000018 ↔ P 2599314876000161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 288812764000018 ≠ iter k 2599314876000161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1106: [2, 6, 7, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5100562 ≠ iter k 45905057 ∧
    iter k 81600274 ≠ iter k 734402465 ∧
    iter k 163106578 ≠ iter k 1467959201 ∧
    iter k 2610065170 ≠ iter k 23490586529 ∧
    iter k 20881633042 ≠ iter k 187934697377 ∧
    iter k 167129673490 ≠ iter k 1504167061409 ∧
    iter k 288812764000018 ≠ iter k 2599314876000161 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1106
