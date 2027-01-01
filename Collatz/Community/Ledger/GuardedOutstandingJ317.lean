set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 317.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 317, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 317 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 317.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ317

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










/-- Cell 0 at j = 317: u = 0 + 317*2 = 634, B = 365266, arrivals 60/101. -/
theorem cell0_arrivals :
    iter 60 365266 = 1 ∧ iter 101 3287393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365266 ↔ P 3287393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 365266 ≠ iter k 3287393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 317: u = 1 + 317*4 = 1269, B = 731026, arrivals 45/80. -/
theorem cell1_arrivals :
    iter 45 731026 = 1 ∧ iter 80 6579233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 731026 ↔ P 6579233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 731026 ≠ iter k 6579233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 317: u = 7 + 317*8 = 2543, B = 1464850, arrivals 119/100. -/
theorem cell2_arrivals :
    iter 119 1464850 = 1 ∧ iter 100 13183649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1464850 ↔ P 13183649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1464850 ≠ iter k 13183649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 317: u = 11 + 317*16 = 5083, B = 2927890, arrivals 120/115. -/
theorem cell3_arrivals :
    iter 120 2927890 = 1 ∧ iter 115 26351009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2927890 ↔ P 26351009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2927890 ≠ iter k 26351009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 317: u = 19 + 317*32 = 10163, B = 5853970, arrivals 159/83. -/
theorem cell4_arrivals :
    iter 159 5853970 = 1 ∧ iter 83 52685729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5853970 ↔ P 52685729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 5853970 = iter 158 52685729 := by
  decide +kernel
/-- Cell 5 at j = 317: u = 3 + 317*64 = 20291, B = 11687698, arrivals 149/103. -/
theorem cell5_arrivals :
    iter 149 11687698 = 1 ∧ iter 103 105189281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11687698 ↔ P 105189281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 148, value 2. -/
theorem cell5_meet : iter 148 11687698 = iter 148 105189281 := by
  decide +kernel
/-- Cell 6 at j = 317: u = 99 + 317*128 = 40675, B = 23428882, arrivals 161/88. -/
theorem cell6_arrivals :
    iter 161 23428882 = 1 ∧ iter 88 210859937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23428882 ↔ P 210859937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 23428882 ≠ iter k 210859937 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 317: u = 35 + 317*256 = 81187, B = 46763794, arrivals 143/135. -/
theorem cell7_arrivals :
    iter 143 46763794 = 1 ∧ iter 135 420874145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46763794 ↔ P 420874145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 142, value 2. -/
theorem cell7_meet : iter 142 46763794 = iter 142 420874145 := by
  decide +kernel
/-- Cell 8 at j = 317: u = 419 + 317*512 = 162723, B = 93728530, arrivals 163/152. -/
theorem cell8_arrivals :
    iter 163 93728530 = 1 ∧ iter 152 843556769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93728530 ↔ P 843556769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 93728530 ≠ iter k 843556769 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 317: u = 675 + 317*1024 = 325283, B = 187363090, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 187363090 = 1 ∧ iter 91 1686267809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187363090 ↔ P 1686267809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 1669214. -/
theorem cell9_meet : iter 29 187363090 = iter 29 1686267809 := by
  decide +kernel
/-- Cell 10 at j = 317: u = 163 + 317*2048 = 649379, B = 374042386, arrivals 122/122. -/
theorem cell10_arrivals :
    iter 122 374042386 = 1 ∧ iter 122 3366381473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 374042386 ↔ P 3366381473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 87, value 64271. -/
theorem cell10_meet : iter 87 374042386 = iter 87 3366381473 := by
  decide +kernel
/-- Cell 11 at j = 317: u = 1187 + 317*4096 = 1299619, B = 748580626, arrivals 109/212. -/
theorem cell11_arrivals :
    iter 109 748580626 = 1 ∧ iter 212 6737225633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748580626 ↔ P 6737225633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 748580626 ≠ iter k 6737225633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 317: u = 7331 + 317*8192 = 2604195, B = 1500016402, arrivals 148/224. -/
theorem cell12_arrivals :
    iter 148 1500016402 = 1 ∧ iter 224 13500147617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1500016402 ↔ P 13500147617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 1500016402 = iter 223 13500147617 := by
  decide +kernel
/-- Cell 13 at j = 317: u = 3235 + 317*16384 = 5196963, B = 2993450770, arrivals 149/157. -/
theorem cell13_arrivals :
    iter 149 2993450770 = 1 ∧ iter 157 26941056929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2993450770 ↔ P 26941056929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 2. -/
theorem cell13_meet : iter 156 2993450770 = iter 156 26941056929 := by
  decide +kernel
/-- Cell 14 at j = 317: u = 11427 + 317*32768 = 10398883, B = 5989756690, arrivals 112/126. -/
theorem cell14_arrivals :
    iter 112 5989756690 = 1 ∧ iter 126 53907810209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5989756690 ↔ P 53907810209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 2. -/
theorem cell14_meet : iter 125 5989756690 = iter 125 53907810209 := by
  decide +kernel
/-- Cell 16 at j = 317: u = 27811 + 317*131072 = 41577635, B = 23948717842, arrivals 152/217. -/
theorem cell16_arrivals :
    iter 152 23948717842 = 1 ∧ iter 217 215538460577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23948717842 ↔ P 215538460577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 23948717842 ≠ iter k 215538460577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 317: u = 224419 + 317*262144 = 83324067, B = 47994662674, arrivals 172/115. -/
theorem cell17_arrivals :
    iter 172 47994662674 = 1 ∧ iter 115 431951964065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47994662674 ↔ P 431951964065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 47994662674 ≠ iter k 431951964065 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 317: u = 93347 + 317*524288 = 166292643, B = 95784562450, arrivals 130/130. -/
theorem cell18_arrivals :
    iter 130 95784562450 = 1 ∧ iter 130 862061062049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95784562450 ↔ P 862061062049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 16706. -/
theorem cell18_meet : iter 70 95784562450 = iter 70 862061062049 := by
  decide +kernel
/-- Cell 28 at j = 317: u = 409824419 + 317*452984832 = 144006016163, B = 82947465309970, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 82947465309970 = 1 ∧ iter 159 746527187789729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82947465309970 ↔ P 746527187789729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 19550819. -/
theorem cell28_meet : iter 87 82947465309970 = iter 87 746527187789729 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 317: [0, 1, 2, 3, 6, 8, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 365266 ≠ iter k 3287393 ∧
    iter k 731026 ≠ iter k 6579233 ∧
    iter k 1464850 ≠ iter k 13183649 ∧
    iter k 2927890 ≠ iter k 26351009 ∧
    iter k 23428882 ≠ iter k 210859937 ∧
    iter k 93728530 ≠ iter k 843556769 ∧
    iter k 748580626 ≠ iter k 6737225633 ∧
    iter k 23948717842 ≠ iter k 215538460577 ∧
    iter k 47994662674 ≠ iter k 431951964065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ317
