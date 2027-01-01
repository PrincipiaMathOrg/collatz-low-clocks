set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3563.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3563, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3563 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3563.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3563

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










/-- Cell 0 at j = 3563: u = 0 + 3563*2 = 7126, B = 4104658, arrivals 76/141. -/
theorem cell0_arrivals :
    iter 76 4104658 = 1 ∧ iter 141 36941921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4104658 ↔ P 36941921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4104658 ≠ iter k 36941921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3563: u = 1 + 3563*4 = 14253, B = 8209810, arrivals 85/74. -/
theorem cell1_arrivals :
    iter 85 8209810 = 1 ∧ iter 74 73888289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8209810 ↔ P 73888289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8209810 ≠ iter k 73888289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3563: u = 7 + 3563*8 = 28511, B = 16422418, arrivals 159/159. -/
theorem cell2_arrivals :
    iter 159 16422418 = 1 ∧ iter 159 147801761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16422418 ↔ P 147801761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 133625. -/
theorem cell2_meet : iter 64 16422418 = iter 64 147801761 := by
  decide +kernel
/-- Cell 3 at j = 3563: u = 11 + 3563*16 = 57019, B = 32843026, arrivals 152/144. -/
theorem cell3_arrivals :
    iter 152 32843026 = 1 ∧ iter 144 295587233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32843026 ↔ P 295587233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 32843026 = iter 151 295587233 := by
  decide +kernel
/-- Cell 4 at j = 3563: u = 19 + 3563*32 = 114035, B = 65684242, arrivals 218/145. -/
theorem cell4_arrivals :
    iter 218 65684242 = 1 ∧ iter 145 591158177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65684242 ↔ P 591158177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65684242 ≠ iter k 591158177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3563: u = 3 + 3563*64 = 228035, B = 131348242, arrivals 146/246. -/
theorem cell5_arrivals :
    iter 146 131348242 = 1 ∧ iter 246 1182134177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131348242 ↔ P 1182134177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 245, value 2. -/
theorem cell5_meet : iter 245 131348242 = iter 245 1182134177 := by
  decide +kernel
/-- Cell 6 at j = 3563: u = 99 + 3563*128 = 456163, B = 262749970, arrivals 155/147. -/
theorem cell6_arrivals :
    iter 155 262749970 = 1 ∧ iter 147 2364749729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262749970 ↔ P 2364749729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 262749970 = iter 154 2364749729 := by
  decide +kernel
/-- Cell 7 at j = 3563: u = 35 + 3563*256 = 912163, B = 525405970, arrivals 221/221. -/
theorem cell7_arrivals :
    iter 221 525405970 = 1 ∧ iter 221 4728653729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525405970 ↔ P 4728653729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 266287115. -/
theorem cell7_meet : iter 20 525405970 = iter 20 4728653729 := by
  decide +kernel
/-- Cell 8 at j = 3563: u = 419 + 3563*512 = 1824675, B = 1051012882, arrivals 203/222. -/
theorem cell8_arrivals :
    iter 203 1051012882 = 1 ∧ iter 222 9459115937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1051012882 ↔ P 9459115937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1051012882 ≠ iter k 9459115937 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3563: u = 675 + 3563*1024 = 3649187, B = 2101931794, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 2101931794 = 1 ∧ iter 150 18917386145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2101931794 ↔ P 18917386145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 70, value 267230. -/
theorem cell9_meet : iter 70 2101931794 = iter 70 18917386145 := by
  decide +kernel
/-- Cell 10 at j = 3563: u = 163 + 3563*2048 = 7297187, B = 4203179794, arrivals 124/94. -/
theorem cell10_arrivals :
    iter 124 4203179794 = 1 ∧ iter 94 37828618145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4203179794 ↔ P 37828618145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 123, value 2. -/
theorem cell10_meet : iter 123 4203179794 = iter 123 37828618145 := by
  decide +kernel
/-- Cell 11 at j = 3563: u = 1187 + 3563*4096 = 14595235, B = 8406855442, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 8406855442 = 1 ∧ iter 122 75661698977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8406855442 ↔ P 75661698977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 39989882. -/
theorem cell11_meet : iter 41 8406855442 = iter 41 75661698977 := by
  decide +kernel
/-- Cell 12 at j = 3563: u = 7331 + 3563*8192 = 29195427, B = 16816566034, arrivals 191/123. -/
theorem cell12_arrivals :
    iter 191 16816566034 = 1 ∧ iter 123 151349094305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16816566034 ↔ P 151349094305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 16816566034 = iter 190 151349094305 := by
  decide +kernel
/-- Cell 13 at j = 3563: u = 3235 + 3563*16384 = 58379427, B = 33626550034, arrivals 124/154. -/
theorem cell13_arrivals :
    iter 124 33626550034 = 1 ∧ iter 154 302638950305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33626550034 ↔ P 302638950305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 33626550034 = iter 153 302638950305 := by
  decide +kernel
/-- Cell 14 at j = 3563: u = 11427 + 3563*32768 = 116763811, B = 67255955218, arrivals 125/312. -/
theorem cell14_arrivals :
    iter 125 67255955218 = 1 ∧ iter 312 605303596961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67255955218 ↔ P 605303596961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67255955218 ≠ iter k 605303596961 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3563: u = 27811 + 3563*131072 = 467037347, B = 269013511954, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 269013511954 = 1 ∧ iter 157 2421121607585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269013511954 ↔ P 2421121607585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 712523. -/
theorem cell16_meet : iter 74 269013511954 = iter 74 2421121607585 := by
  decide +kernel
/-- Cell 17 at j = 3563: u = 224419 + 3563*262144 = 934243491, B = 538124250898, arrivals 231/231. -/
theorem cell17_arrivals :
    iter 231 538124250898 = 1 ∧ iter 231 4843118258081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538124250898 ↔ P 4843118258081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 90, value 1284221. -/
theorem cell17_meet : iter 90 538124250898 = iter 90 4843118258081 := by
  decide +kernel
/-- Cell 18 at j = 3563: u = 93347 + 3563*524288 = 1868131491, B = 1076043738898, arrivals 270/270. -/
theorem cell18_arrivals :
    iter 270 1076043738898 = 1 ∧ iter 270 9684393650081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076043738898 ↔ P 9684393650081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 101221211. -/
theorem cell18_meet : iter 53 1076043738898 = iter 53 9684393650081 := by
  decide +kernel
/-- Cell 28 at j = 3563: u = 409824419 + 3563*452984832 = 1614394780835, B = 929891393761042, arrivals 164/137. -/
theorem cell28_arrivals :
    iter 164 929891393761042 = 1 ∧ iter 137 8369022543849377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 929891393761042 ↔ P 8369022543849377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 929891393761042 ≠ iter k 8369022543849377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3563: [0, 1, 4, 8, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4104658 ≠ iter k 36941921 ∧
    iter k 8209810 ≠ iter k 73888289 ∧
    iter k 65684242 ≠ iter k 591158177 ∧
    iter k 1051012882 ≠ iter k 9459115937 ∧
    iter k 67255955218 ≠ iter k 605303596961 ∧
    iter k 929891393761042 ≠ iter k 8369022543849377 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3563
