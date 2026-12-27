set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2072.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2072, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2072 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2072.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2072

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










/-- Cell 0 at j = 2072: u = 0 + 2072*2 = 4144, B = 2387026, arrivals 107/107. -/
theorem cell0_arrivals :
    iter 107 2387026 = 1 ∧ iter 107 21483233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2387026 ↔ P 21483233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 5834. -/
theorem cell0_meet : iter 80 2387026 = iter 80 21483233 := by
  decide +kernel
/-- Cell 1 at j = 2072: u = 1 + 2072*4 = 8289, B = 4774546, arrivals 146/70. -/
theorem cell1_arrivals :
    iter 146 4774546 = 1 ∧ iter 70 42970913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4774546 ↔ P 42970913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4774546 = iter 145 42970913 := by
  decide +kernel
/-- Cell 2 at j = 2072: u = 7 + 2072*8 = 16583, B = 9551890, arrivals 71/74. -/
theorem cell2_arrivals :
    iter 71 9551890 = 1 ∧ iter 74 85967009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9551890 ↔ P 85967009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9551890 ≠ iter k 85967009 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2072: u = 11 + 2072*16 = 33163, B = 19101970, arrivals 156/137. -/
theorem cell3_arrivals :
    iter 156 19101970 = 1 ∧ iter 137 171917729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19101970 ↔ P 171917729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19101970 ≠ iter k 171917729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2072: u = 19 + 2072*32 = 66323, B = 38202130, arrivals 76/76. -/
theorem cell4_arrivals :
    iter 76 38202130 = 1 ∧ iter 76 343819169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38202130 ↔ P 343819169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 4840418. -/
theorem cell4_meet : iter 22 38202130 = iter 22 343819169 := by
  decide +kernel
/-- Cell 5 at j = 2072: u = 3 + 2072*64 = 132611, B = 76384018, arrivals 112/112. -/
theorem cell5_arrivals :
    iter 112 76384018 = 1 ∧ iter 112 687456161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76384018 ↔ P 687456161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 9678269. -/
theorem cell5_meet : iter 22 76384018 = iter 22 687456161 := by
  decide +kernel
/-- Cell 6 at j = 2072: u = 99 + 2072*128 = 265315, B = 152821522, arrivals 197/113. -/
theorem cell6_arrivals :
    iter 197 152821522 = 1 ∧ iter 113 1375393697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152821522 ↔ P 1375393697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 196, value 2. -/
theorem cell6_meet : iter 196 152821522 = iter 196 1375393697 := by
  decide +kernel
/-- Cell 7 at j = 2072: u = 35 + 2072*256 = 530467, B = 305549074, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 305549074 = 1 ∧ iter 141 2749941665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305549074 ↔ P 2749941665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 30589409. -/
theorem cell7_meet : iter 16 305549074 = iter 16 2749941665 := by
  decide +kernel
/-- Cell 8 at j = 2072: u = 419 + 2072*512 = 1061283, B = 611299090, arrivals 161/161. -/
theorem cell8_arrivals :
    iter 161 611299090 = 1 ∧ iter 161 5501691809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611299090 ↔ P 5501691809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 45899201. -/
theorem cell8_meet : iter 18 611299090 = iter 18 5501691809 := by
  decide +kernel
/-- Cell 9 at j = 2072: u = 675 + 2072*1024 = 2122403, B = 1222504210, arrivals 108/143. -/
theorem cell9_arrivals :
    iter 108 1222504210 = 1 ∧ iter 143 11002537889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222504210 ↔ P 11002537889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1222504210 ≠ iter k 11002537889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2072: u = 163 + 2072*2048 = 4243619, B = 2444324626, arrivals 117/182. -/
theorem cell10_arrivals :
    iter 117 2444324626 = 1 ∧ iter 182 21998921633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2444324626 ↔ P 21998921633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2444324626 ≠ iter k 21998921633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2072: u = 1187 + 2072*4096 = 8488099, B = 4889145106, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4889145106 = 1 ∧ iter 156 44002305953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4889145106 ↔ P 44002305953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 3062621. -/
theorem cell11_meet : iter 36 4889145106 = iter 36 44002305953 := by
  decide +kernel
/-- Cell 12 at j = 2072: u = 7331 + 2072*8192 = 16981155, B = 9781145362, arrivals 146/157. -/
theorem cell12_arrivals :
    iter 146 9781145362 = 1 ∧ iter 157 88030308257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9781145362 ↔ P 88030308257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9781145362 ≠ iter k 88030308257 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2072: u = 3235 + 2072*16384 = 33950883, B = 19555708690, arrivals 112/269. -/
theorem cell13_arrivals :
    iter 112 19555708690 = 1 ∧ iter 269 176001378209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19555708690 ↔ P 176001378209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19555708690 ≠ iter k 176001378209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2072: u = 11427 + 2072*32768 = 67906723, B = 39114272530, arrivals 121/121. -/
theorem cell14_arrivals :
    iter 121 39114272530 = 1 ∧ iter 121 352028452769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39114272530 ↔ P 352028452769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 40, value 41346551. -/
theorem cell14_meet : iter 40 39114272530 = iter 40 352028452769 := by
  decide +kernel
/-- Cell 16 at j = 2072: u = 27811 + 2072*131072 = 271608995, B = 156446781202, arrivals 226/226. -/
theorem cell16_arrivals :
    iter 226 156446781202 = 1 ∧ iter 226 1408021030817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156446781202 ↔ P 1408021030817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 95, value 35003. -/
theorem cell16_meet : iter 95 156446781202 = iter 95 1408021030817 := by
  decide +kernel
/-- Cell 17 at j = 2072: u = 224419 + 2072*262144 = 543386787, B = 312990789394, arrivals 124/273. -/
theorem cell17_arrivals :
    iter 124 312990789394 = 1 ∧ iter 273 2816917104545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312990789394 ↔ P 2816917104545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 312990789394 ≠ iter k 2816917104545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2072: u = 93347 + 2072*524288 = 1086418083, B = 625776815890, arrivals 163/125. -/
theorem cell18_arrivals :
    iter 163 625776815890 = 1 ∧ iter 125 5631991343009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 625776815890 ↔ P 5631991343009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 625776815890 = iter 162 5631991343009 := by
  decide +kernel
/-- Cell 28 at j = 2072: u = 409824419 + 2072*452984832 = 938994396323, B = 540860772282130, arrivals 317/176. -/
theorem cell28_arrivals :
    iter 317 540860772282130 = 1 ∧ iter 176 4867746950539169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540860772282130 ↔ P 4867746950539169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 540860772282130 ≠ iter k 4867746950539169 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2072: [2, 3, 9, 10, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9551890 ≠ iter k 85967009 ∧
    iter k 19101970 ≠ iter k 171917729 ∧
    iter k 1222504210 ≠ iter k 11002537889 ∧
    iter k 2444324626 ≠ iter k 21998921633 ∧
    iter k 9781145362 ≠ iter k 88030308257 ∧
    iter k 19555708690 ≠ iter k 176001378209 ∧
    iter k 312990789394 ≠ iter k 2816917104545 ∧
    iter k 540860772282130 ≠ iter k 4867746950539169 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2072
