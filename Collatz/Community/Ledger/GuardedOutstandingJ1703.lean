set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1703.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1703, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1703 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1703.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1703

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










/-- Cell 0 at j = 1703: u = 0 + 1703*2 = 3406, B = 1961938, arrivals 129/129. -/
theorem cell0_arrivals :
    iter 129 1961938 = 1 ∧ iter 129 17657441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1961938 ↔ P 17657441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 223985. -/
theorem cell0_meet : iter 38 1961938 = iter 38 17657441 := by
  decide +kernel
/-- Cell 1 at j = 1703: u = 1 + 1703*4 = 6813, B = 3924370, arrivals 103/68. -/
theorem cell1_arrivals :
    iter 103 3924370 = 1 ∧ iter 68 35319329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3924370 ↔ P 35319329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3924370 ≠ iter k 35319329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1703: u = 7 + 1703*8 = 13631, B = 7851538, arrivals 104/131. -/
theorem cell2_arrivals :
    iter 104 7851538 = 1 ∧ iter 131 70663841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7851538 ↔ P 70663841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7851538 ≠ iter k 70663841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1703: u = 11 + 1703*16 = 27259, B = 15701266, arrivals 105/70. -/
theorem cell3_arrivals :
    iter 105 15701266 = 1 ∧ iter 70 141311393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15701266 ↔ P 141311393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15701266 ≠ iter k 141311393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1703: u = 19 + 1703*32 = 54515, B = 31400722, arrivals 106/190. -/
theorem cell4_arrivals :
    iter 106 31400722 = 1 ∧ iter 190 282606497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31400722 ↔ P 282606497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 189, value 2. -/
theorem cell4_meet : iter 189 31400722 = iter 189 282606497 := by
  decide +kernel
/-- Cell 5 at j = 1703: u = 3 + 1703*64 = 108995, B = 62781202, arrivals 137/137. -/
theorem cell5_arrivals :
    iter 137 62781202 = 1 ∧ iter 137 565030817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62781202 ↔ P 565030817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 5966039. -/
theorem cell5_meet : iter 24 62781202 = iter 24 565030817 := by
  decide +kernel
/-- Cell 6 at j = 1703: u = 99 + 1703*128 = 218083, B = 125615890, arrivals 192/108. -/
theorem cell6_arrivals :
    iter 192 125615890 = 1 ∧ iter 108 1130543009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125615890 ↔ P 1130543009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 125615890 = iter 191 1130543009 := by
  decide +kernel
/-- Cell 7 at j = 1703: u = 35 + 1703*256 = 436003, B = 251137810, arrivals 258/109. -/
theorem cell7_arrivals :
    iter 258 251137810 = 1 ∧ iter 109 2260240289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251137810 ↔ P 2260240289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 251137810 ≠ iter k 2260240289 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1703: u = 419 + 1703*512 = 872355, B = 502476562, arrivals 148/110. -/
theorem cell8_arrivals :
    iter 148 502476562 = 1 ∧ iter 110 4522289057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502476562 ↔ P 4522289057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 147, value 2. -/
theorem cell8_meet : iter 147 502476562 = iter 147 4522289057 := by
  decide +kernel
/-- Cell 9 at j = 1703: u = 675 + 1703*1024 = 1744547, B = 1004859154, arrivals 195/195. -/
theorem cell9_arrivals :
    iter 195 1004859154 = 1 ∧ iter 195 9043732385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004859154 ↔ P 9043732385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 73, value 47909. -/
theorem cell9_meet : iter 73 1004859154 = iter 73 9043732385 := by
  decide +kernel
/-- Cell 10 at j = 1703: u = 163 + 1703*2048 = 3487907, B = 2009034514, arrivals 74/280. -/
theorem cell10_arrivals :
    iter 74 2009034514 = 1 ∧ iter 280 18081310625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2009034514 ↔ P 18081310625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 279, value 2. -/
theorem cell10_meet : iter 279 2009034514 = iter 279 18081310625 := by
  decide +kernel
/-- Cell 11 at j = 1703: u = 1187 + 1703*4096 = 6976675, B = 4018564882, arrivals 140/140. -/
theorem cell11_arrivals :
    iter 140 4018564882 = 1 ∧ iter 140 36167083937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4018564882 ↔ P 36167083937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 35801291. -/
theorem cell11_meet : iter 29 4018564882 = iter 29 36167083937 := by
  decide +kernel
/-- Cell 12 at j = 1703: u = 7331 + 1703*8192 = 13958307, B = 8039984914, arrivals 141/263. -/
theorem cell12_arrivals :
    iter 141 8039984914 = 1 ∧ iter 263 72359864225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8039984914 ↔ P 72359864225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 262, value 2. -/
theorem cell12_meet : iter 262 8039984914 = iter 262 72359864225 := by
  decide +kernel
/-- Cell 13 at j = 1703: u = 3235 + 1703*16384 = 27905187, B = 16073387794, arrivals 153/199. -/
theorem cell13_arrivals :
    iter 153 16073387794 = 1 ∧ iter 199 144660490145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16073387794 ↔ P 144660490145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 198, value 2. -/
theorem cell13_meet : iter 198 16073387794 = iter 198 144660490145 := by
  decide +kernel
/-- Cell 14 at j = 1703: u = 11427 + 1703*32768 = 55815331, B = 32149630738, arrivals 116/219. -/
theorem cell14_arrivals :
    iter 116 32149630738 = 1 ∧ iter 219 289346676641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32149630738 ↔ P 289346676641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 32149630738 ≠ iter k 289346676641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1703: u = 27811 + 1703*131072 = 223243427, B = 128588214034, arrivals 118/118. -/
theorem cell16_arrivals :
    iter 118 128588214034 = 1 ∧ iter 118 1157293926305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128588214034 ↔ P 1157293926305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 190931510. -/
theorem cell16_meet : iter 30 128588214034 = iter 30 1157293926305 := by
  decide +kernel
/-- Cell 17 at j = 1703: u = 224419 + 1703*262144 = 446655651, B = 257273655058, arrivals 84/176. -/
theorem cell17_arrivals :
    iter 84 257273655058 = 1 ∧ iter 176 2315462895521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257273655058 ↔ P 2315462895521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 257273655058 = iter 175 2315462895521 := by
  decide +kernel
/-- Cell 18 at j = 1703: u = 93347 + 1703*524288 = 892955811, B = 514342547218, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 514342547218 = 1 ∧ iter 147 4629082924961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514342547218 ↔ P 4629082924961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 3583937. -/
theorem cell18_meet : iter 52 514342547218 = iter 52 4629082924961 := by
  decide +kernel
/-- Cell 28 at j = 1703: u = 409824419 + 1703*452984832 = 771842993315, B = 444581564149522, arrivals 293/209. -/
theorem cell28_arrivals :
    iter 293 444581564149522 = 1 ∧ iter 209 4001234077345697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444581564149522 ↔ P 4001234077345697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 292, value 2. -/
theorem cell28_meet : iter 292 444581564149522 = iter 292 4001234077345697 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1703: [1, 2, 3, 7, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3924370 ≠ iter k 35319329 ∧
    iter k 7851538 ≠ iter k 70663841 ∧
    iter k 15701266 ≠ iter k 141311393 ∧
    iter k 251137810 ≠ iter k 2260240289 ∧
    iter k 32149630738 ≠ iter k 289346676641 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1703
