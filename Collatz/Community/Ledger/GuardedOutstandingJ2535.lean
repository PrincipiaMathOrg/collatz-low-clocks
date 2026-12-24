set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2535.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2535, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2535 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2535.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2535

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










/-- Cell 0 at j = 2535: u = 0 + 2535*2 = 5070, B = 2920402, arrivals 131/112. -/
theorem cell0_arrivals :
    iter 131 2920402 = 1 ∧ iter 112 26283617 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2920402 ↔ P 26283617 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2920402 ≠ iter k 26283617 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2535: u = 1 + 2535*4 = 10141, B = 5841298, arrivals 64/121. -/
theorem cell1_arrivals :
    iter 64 5841298 = 1 ∧ iter 121 52571681 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5841298 ↔ P 52571681 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5841298 ≠ iter k 52571681 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2535: u = 7 + 2535*8 = 20287, B = 11685394, arrivals 76/271. -/
theorem cell2_arrivals :
    iter 76 11685394 = 1 ∧ iter 271 105168545 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11685394 ↔ P 105168545 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11685394 ≠ iter k 105168545 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2535: u = 11 + 2535*16 = 40571, B = 23368978, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 23368978 = 1 ∧ iter 134 210320801 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23368978 ↔ P 210320801 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 52049. -/
theorem cell3_meet : iter 31 23368978 = iter 31 210320801 := by
  decide +kernel
/-- Cell 4 at j = 2535: u = 19 + 2535*32 = 81139, B = 46736146, arrivals 124/246. -/
theorem cell4_arrivals :
    iter 124 46736146 = 1 ∧ iter 246 420625313 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46736146 ↔ P 420625313 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 245, value 2. -/
theorem cell4_meet : iter 245 46736146 = iter 245 420625313 := by
  decide +kernel
/-- Cell 5 at j = 2535: u = 3 + 2535*64 = 162243, B = 93452050, arrivals 117/136. -/
theorem cell5_arrivals :
    iter 117 93452050 = 1 ∧ iter 136 841068449 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93452050 ↔ P 841068449 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 93452050 ≠ iter k 841068449 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2535: u = 99 + 2535*128 = 324579, B = 186957586, arrivals 137/126. -/
theorem cell6_arrivals :
    iter 137 186957586 = 1 ∧ iter 126 1682618273 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186957586 ↔ P 1682618273 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 186957586 ≠ iter k 1682618273 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2535: u = 35 + 2535*256 = 648995, B = 373821202, arrivals 138/127. -/
theorem cell7_arrivals :
    iter 138 373821202 = 1 ∧ iter 127 3364390817 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373821202 ↔ P 3364390817 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 373821202 ≠ iter k 3364390817 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2535: u = 419 + 2535*512 = 1298339, B = 747843346, arrivals 120/109. -/
theorem cell8_arrivals :
    iter 120 747843346 = 1 ∧ iter 109 6730590113 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747843346 ↔ P 6730590113 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 747843346 ≠ iter k 6730590113 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2535: u = 675 + 2535*1024 = 2596515, B = 1495592722, arrivals 121/110. -/
theorem cell9_arrivals :
    iter 121 1495592722 = 1 ∧ iter 110 13460334497 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1495592722 ↔ P 13460334497 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1495592722 ≠ iter k 13460334497 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2535: u = 163 + 2535*2048 = 5191843, B = 2990501650, arrivals 122/111. -/
theorem cell10_arrivals :
    iter 122 2990501650 = 1 ∧ iter 111 26914514849 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2990501650 ↔ P 26914514849 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2990501650 ≠ iter k 26914514849 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2535: u = 1187 + 2535*4096 = 10384547, B = 5981499154, arrivals 126/126. -/
theorem cell11_arrivals :
    iter 126 5981499154 = 1 ∧ iter 126 53833492385 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5981499154 ↔ P 53833492385 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 71, value 1140689. -/
theorem cell11_meet : iter 71 5981499154 = iter 71 53833492385 := by
  decide +kernel
/-- Cell 12 at j = 2535: u = 7331 + 2535*8192 = 20774051, B = 11965853458, arrivals 243/151. -/
theorem cell12_arrivals :
    iter 243 11965853458 = 1 ∧ iter 151 107692681121 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11965853458 ↔ P 107692681121 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 242, value 2. -/
theorem cell12_meet : iter 242 11965853458 = iter 242 107692681121 := by
  decide +kernel
/-- Cell 13 at j = 2535: u = 3235 + 2535*16384 = 41536675, B = 23925124882, arrivals 114/209. -/
theorem cell13_arrivals :
    iter 114 23925124882 = 1 ∧ iter 209 215326123937 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23925124882 ↔ P 215326123937 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23925124882 ≠ iter k 215326123937 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2535: u = 11427 + 2535*32768 = 83078307, B = 47853104914, arrivals 115/145. -/
theorem cell14_arrivals :
    iter 115 47853104914 = 1 ∧ iter 145 430677944225 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47853104914 ↔ P 430677944225 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 144, value 2. -/
theorem cell14_meet : iter 144 47853104914 = iter 144 430677944225 := by
  decide +kernel
/-- Cell 16 at j = 2535: u = 27811 + 2535*131072 = 332295331, B = 191402110738, arrivals 193/117. -/
theorem cell16_arrivals :
    iter 193 191402110738 = 1 ∧ iter 117 1722618996641 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191402110738 ↔ P 1722618996641 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 191402110738 = iter 192 1722618996641 := by
  decide +kernel
/-- Cell 17 at j = 2535: u = 224419 + 2535*262144 = 664759459, B = 382901448466, arrivals 91/221. -/
theorem cell17_arrivals :
    iter 91 382901448466 = 1 ∧ iter 221 3446113036193 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382901448466 ↔ P 3446113036193 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 382901448466 = iter 220 3446113036193 := by
  decide +kernel
/-- Cell 18 at j = 2535: u = 93347 + 2535*524288 = 1329163427, B = 765598134034, arrivals 149/133. -/
theorem cell18_arrivals :
    iter 149 765598134034 = 1 ∧ iter 133 6890383206305 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765598134034 ↔ P 6890383206305 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 2. -/
theorem cell18_meet : iter 148 765598134034 = iter 148 6890383206305 := by
  decide +kernel
/-- Cell 28 at j = 2535: u = 409824419 + 2535*452984832 = 1148726373539, B = 661666391158546, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 661666391158546 = 1 ∧ iter 254 5954997520426913 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661666391158546 ↔ P 5954997520426913 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 106, value 24095. -/
theorem cell28_meet : iter 106 661666391158546 = iter 106 5954997520426913 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 2535: [0, 1, 2, 5, 6, 7, 8, 9, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2920402 ≠ iter k 26283617 ∧
    iter k 5841298 ≠ iter k 52571681 ∧
    iter k 11685394 ≠ iter k 105168545 ∧
    iter k 93452050 ≠ iter k 841068449 ∧
    iter k 186957586 ≠ iter k 1682618273 ∧
    iter k 373821202 ≠ iter k 3364390817 ∧
    iter k 747843346 ≠ iter k 6730590113 ∧
    iter k 1495592722 ≠ iter k 13460334497 ∧
    iter k 2990501650 ≠ iter k 26914514849 ∧
    iter k 23925124882 ≠ iter k 215326123937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2535
