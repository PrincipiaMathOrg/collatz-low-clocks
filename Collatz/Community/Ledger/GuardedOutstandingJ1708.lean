set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1708.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1708, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1708 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1708.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1708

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










/-- Cell 0 at j = 1708: u = 0 + 1708*2 = 3416, B = 1967698, arrivals 75/113. -/
theorem cell0_arrivals :
    iter 75 1967698 = 1 ∧ iter 113 17709281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1967698 ↔ P 17709281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1967698 = iter 112 17709281 := by
  decide +kernel
/-- Cell 1 at j = 1708: u = 1 + 1708*4 = 6833, B = 3935890, arrivals 84/122. -/
theorem cell1_arrivals :
    iter 84 3935890 = 1 ∧ iter 122 35423009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3935890 ↔ P 35423009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 121, value 2. -/
theorem cell1_meet : iter 121 3935890 = iter 121 35423009 := by
  decide +kernel
/-- Cell 2 at j = 1708: u = 7 + 1708*8 = 13671, B = 7874578, arrivals 169/99. -/
theorem cell2_arrivals :
    iter 169 7874578 = 1 ∧ iter 99 70871201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7874578 ↔ P 70871201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 7874578 = iter 168 70871201 := by
  decide +kernel
/-- Cell 3 at j = 1708: u = 11 + 1708*16 = 27339, B = 15747346, arrivals 78/100. -/
theorem cell3_arrivals :
    iter 78 15747346 = 1 ∧ iter 100 141726113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15747346 ↔ P 141726113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 99, value 2. -/
theorem cell3_meet : iter 99 15747346 = iter 99 141726113 := by
  decide +kernel
/-- Cell 4 at j = 1708: u = 19 + 1708*32 = 54675, B = 31492882, arrivals 79/79. -/
theorem cell4_arrivals :
    iter 79 31492882 = 1 ∧ iter 79 283435937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31492882 ↔ P 283435937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 1667. -/
theorem cell4_meet : iter 57 31492882 = iter 57 283435937 := by
  decide +kernel
/-- Cell 5 at j = 1708: u = 3 + 1708*64 = 109315, B = 62965522, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 62965522 = 1 ∧ iter 102 566689697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62965522 ↔ P 566689697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 71, value 108074. -/
theorem cell5_meet : iter 71 62965522 = iter 71 566689697 := by
  decide +kernel
/-- Cell 6 at j = 1708: u = 99 + 1708*128 = 218723, B = 125984530, arrivals 119/103. -/
theorem cell6_arrivals :
    iter 119 125984530 = 1 ∧ iter 103 1133860769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125984530 ↔ P 1133860769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 118, value 2. -/
theorem cell6_meet : iter 118 125984530 = iter 118 1133860769 := by
  decide +kernel
/-- Cell 7 at j = 1708: u = 35 + 1708*256 = 437283, B = 251875090, arrivals 212/212. -/
theorem cell7_arrivals :
    iter 212 251875090 = 1 ∧ iter 212 2266875809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251875090 ↔ P 2266875809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25215950. -/
theorem cell7_meet : iter 16 251875090 = iter 16 2266875809 := by
  decide +kernel
/-- Cell 8 at j = 1708: u = 419 + 1708*512 = 874915, B = 503951122, arrivals 175/129. -/
theorem cell8_arrivals :
    iter 175 503951122 = 1 ∧ iter 129 4535560097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503951122 ↔ P 4535560097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 174, value 2. -/
theorem cell8_meet : iter 174 503951122 = iter 174 4535560097 := by
  decide +kernel
/-- Cell 9 at j = 1708: u = 675 + 1708*1024 = 1749667, B = 1007808274, arrivals 138/187. -/
theorem cell9_arrivals :
    iter 138 1007808274 = 1 ∧ iter 187 9070274465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007808274 ↔ P 9070274465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1007808274 ≠ iter k 9070274465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1708: u = 163 + 1708*2048 = 3498147, B = 2014932754, arrivals 107/107. -/
theorem cell10_arrivals :
    iter 107 2014932754 = 1 ∧ iter 107 18134394785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2014932754 ↔ P 18134394785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 66, value 16868. -/
theorem cell10_meet : iter 66 2014932754 = iter 66 18134394785 := by
  decide +kernel
/-- Cell 11 at j = 1708: u = 1187 + 1708*4096 = 6997155, B = 4030361362, arrivals 132/86. -/
theorem cell11_arrivals :
    iter 132 4030361362 = 1 ∧ iter 86 36273252257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4030361362 ↔ P 36273252257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 131, value 2. -/
theorem cell11_meet : iter 131 4030361362 = iter 131 36273252257 := by
  decide +kernel
/-- Cell 12 at j = 1708: u = 7331 + 1708*8192 = 13999267, B = 8063577874, arrivals 190/282. -/
theorem cell12_arrivals :
    iter 190 8063577874 = 1 ∧ iter 282 72572200865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8063577874 ↔ P 72572200865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 281, value 2. -/
theorem cell12_meet : iter 281 8063577874 = iter 281 72572200865 := by
  decide +kernel
/-- Cell 13 at j = 1708: u = 3235 + 1708*16384 = 27987107, B = 16120573714, arrivals 115/470. -/
theorem cell13_arrivals :
    iter 115 16120573714 = 1 ∧ iter 470 145085163425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16120573714 ↔ P 145085163425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16120573714 ≠ iter k 145085163425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1708: u = 11427 + 1708*32768 = 55979171, B = 32244002578, arrivals 127/181. -/
theorem cell14_arrivals :
    iter 127 32244002578 = 1 ∧ iter 181 290196023201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32244002578 ↔ P 290196023201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 32244002578 = iter 180 290196023201 := by
  decide +kernel
/-- Cell 16 at j = 1708: u = 27811 + 1708*131072 = 223898787, B = 128965701394, arrivals 221/148. -/
theorem cell16_arrivals :
    iter 221 128965701394 = 1 ∧ iter 148 1160691312545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128965701394 ↔ P 1160691312545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 128965701394 ≠ iter k 1160691312545 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1708: u = 224419 + 1708*262144 = 447966371, B = 258028629778, arrivals 114/198. -/
theorem cell17_arrivals :
    iter 114 258028629778 = 1 ∧ iter 198 2322257668001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258028629778 ↔ P 2322257668001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 258028629778 = iter 197 2322257668001 := by
  decide +kernel
/-- Cell 18 at j = 1708: u = 93347 + 1708*524288 = 895577251, B = 515852496658, arrivals 150/315. -/
theorem cell18_arrivals :
    iter 150 515852496658 = 1 ∧ iter 315 4642672469921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515852496658 ↔ P 4642672469921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 515852496658 ≠ iter k 4642672469921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1708: u = 409824419 + 1708*452984832 = 774107917475, B = 445886160465682, arrivals 220/201. -/
theorem cell28_arrivals :
    iter 220 445886160465682 = 1 ∧ iter 201 4012975444191137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445886160465682 ↔ P 4012975444191137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 445886160465682 ≠ iter k 4012975444191137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1708: [9, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1007808274 ≠ iter k 9070274465 ∧
    iter k 16120573714 ≠ iter k 145085163425 ∧
    iter k 128965701394 ≠ iter k 1160691312545 ∧
    iter k 515852496658 ≠ iter k 4642672469921 ∧
    iter k 445886160465682 ≠ iter k 4012975444191137 :=
  ⟨cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1708
