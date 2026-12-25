set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2559.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2559, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2559 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2559.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2559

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










/-- Cell 0 at j = 2559: u = 0 + 2559*2 = 5118, B = 2948050, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 2948050 = 1 ∧ iter 82 26532449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2948050 ↔ P 26532449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 14024. -/
theorem cell0_meet : iter 41 2948050 = iter 41 26532449 := by
  decide +kernel
/-- Cell 1 at j = 2559: u = 1 + 2559*4 = 10237, B = 5896594, arrivals 113/83. -/
theorem cell1_arrivals :
    iter 113 5896594 = 1 ∧ iter 83 53069345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5896594 ↔ P 53069345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5896594 = iter 112 53069345 := by
  decide +kernel
/-- Cell 2 at j = 2559: u = 7 + 2559*8 = 20479, B = 11795986, arrivals 84/122. -/
theorem cell2_arrivals :
    iter 84 11795986 = 1 ∧ iter 122 106163873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11795986 ↔ P 106163873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11795986 = iter 121 106163873 := by
  decide +kernel
/-- Cell 3 at j = 2559: u = 11 + 2559*16 = 40955, B = 23590162, arrivals 115/161. -/
theorem cell3_arrivals :
    iter 115 23590162 = 1 ∧ iter 161 212311457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23590162 ↔ P 212311457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 23590162 = iter 160 212311457 := by
  decide +kernel
/-- Cell 4 at j = 2559: u = 19 + 2559*32 = 81907, B = 47178514, arrivals 86/162. -/
theorem cell4_arrivals :
    iter 86 47178514 = 1 ∧ iter 162 424606625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47178514 ↔ P 424606625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 47178514 = iter 161 424606625 := by
  decide +kernel
/-- Cell 5 at j = 2559: u = 3 + 2559*64 = 163779, B = 94336786, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 94336786 = 1 ∧ iter 125 849031073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94336786 ↔ P 849031073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 215885. -/
theorem cell5_meet : iter 69 94336786 = iter 69 849031073 := by
  decide +kernel
/-- Cell 6 at j = 2559: u = 99 + 2559*128 = 327651, B = 188727058, arrivals 118/61. -/
theorem cell6_arrivals :
    iter 118 188727058 = 1 ∧ iter 61 1698543521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188727058 ↔ P 1698543521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 188727058 ≠ iter k 1698543521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2559: u = 35 + 2559*256 = 655139, B = 377360146, arrivals 249/249. -/
theorem cell7_arrivals :
    iter 249 377360146 = 1 ∧ iter 249 3396241313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377360146 ↔ P 3396241313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 85001906. -/
theorem cell7_meet : iter 18 377360146 = iter 18 3396241313 := by
  decide +kernel
/-- Cell 8 at j = 2559: u = 419 + 2559*512 = 1310627, B = 754921234, arrivals 120/212. -/
theorem cell8_arrivals :
    iter 120 754921234 = 1 ∧ iter 212 6794291105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 754921234 ↔ P 6794291105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 211, value 2. -/
theorem cell8_meet : iter 211 754921234 = iter 211 6794291105 := by
  decide +kernel
/-- Cell 9 at j = 2559: u = 675 + 2559*1024 = 2621091, B = 1509748498, arrivals 194/91. -/
theorem cell9_arrivals :
    iter 194 1509748498 = 1 ∧ iter 91 13587736481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1509748498 ↔ P 13587736481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1509748498 ≠ iter k 13587736481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2559: u = 163 + 2559*2048 = 5240995, B = 3018813202, arrivals 252/252. -/
theorem cell10_arrivals :
    iter 252 3018813202 = 1 ∧ iter 252 27169318817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3018813202 ↔ P 27169318817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 44, value 5384981. -/
theorem cell10_meet : iter 44 3018813202 = iter 44 27169318817 := by
  decide +kernel
/-- Cell 11 at j = 2559: u = 1187 + 2559*4096 = 10482851, B = 6038122258, arrivals 261/253. -/
theorem cell11_arrivals :
    iter 261 6038122258 = 1 ∧ iter 253 54343100321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6038122258 ↔ P 54343100321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 260, value 2. -/
theorem cell11_meet : iter 260 6038122258 = iter 260 54343100321 := by
  decide +kernel
/-- Cell 12 at j = 2559: u = 7331 + 2559*8192 = 20970659, B = 12079099666, arrivals 140/197. -/
theorem cell12_arrivals :
    iter 140 12079099666 = 1 ∧ iter 197 108711896993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12079099666 ↔ P 108711896993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12079099666 ≠ iter k 108711896993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2559: u = 3235 + 2559*16384 = 41929891, B = 24151617298, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 24151617298 = 1 ∧ iter 171 217364555681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24151617298 ↔ P 217364555681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 61, value 6469571. -/
theorem cell13_meet : iter 61 24151617298 = iter 61 217364555681 := by
  decide +kernel
/-- Cell 14 at j = 2559: u = 11427 + 2559*32768 = 83864739, B = 48306089746, arrivals 218/199. -/
theorem cell14_arrivals :
    iter 218 48306089746 = 1 ∧ iter 199 434754807713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48306089746 ↔ P 434754807713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48306089746 ≠ iter k 434754807713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2559: u = 27811 + 2559*131072 = 335441059, B = 193214050066, arrivals 147/147. -/
theorem cell16_arrivals :
    iter 147 193214050066 = 1 ∧ iter 147 1738926450593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193214050066 ↔ P 1738926450593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 122, value 1541. -/
theorem cell16_meet : iter 122 193214050066 = iter 122 1738926450593 := by
  decide +kernel
/-- Cell 17 at j = 2559: u = 224419 + 2559*262144 = 671050915, B = 386525327122, arrivals 145/118. -/
theorem cell17_arrivals :
    iter 145 386525327122 = 1 ∧ iter 118 3478727944097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386525327122 ↔ P 3478727944097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 386525327122 ≠ iter k 3478727944097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2559: u = 93347 + 2559*524288 = 1341746339, B = 772845891346, arrivals 149/149. -/
theorem cell18_arrivals :
    iter 149 772845891346 = 1 ∧ iter 149 6955613022113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 772845891346 ↔ P 6955613022113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 129244472. -/
theorem cell18_meet : iter 49 772845891346 = iter 49 6955613022113 := by
  decide +kernel
/-- Cell 28 at j = 2559: u = 409824419 + 2559*452984832 = 1159598009507, B = 667928453476114, arrivals 235/235. -/
theorem cell28_arrivals :
    iter 235 667928453476114 = 1 ∧ iter 235 6011356081285025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 667928453476114 ↔ P 6011356081285025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 7715. -/
theorem cell28_meet : iter 198 667928453476114 = iter 198 6011356081285025 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2559: [6, 9, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 188727058 ≠ iter k 1698543521 ∧
    iter k 1509748498 ≠ iter k 13587736481 ∧
    iter k 12079099666 ≠ iter k 108711896993 ∧
    iter k 48306089746 ≠ iter k 434754807713 ∧
    iter k 386525327122 ≠ iter k 3478727944097 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2559
