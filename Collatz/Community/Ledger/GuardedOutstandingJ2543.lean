set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2543.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2543, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2543 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2543.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2543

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










/-- Cell 0 at j = 2543: u = 0 + 2543*2 = 5086, B = 2929618, arrivals 139/47. -/
theorem cell0_arrivals :
    iter 139 2929618 = 1 ∧ iter 47 26366561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2929618 ↔ P 26366561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2929618 = iter 138 26366561 := by
  decide +kernel
/-- Cell 1 at j = 2543: u = 1 + 2543*4 = 10173, B = 5859730, arrivals 83/102. -/
theorem cell1_arrivals :
    iter 83 5859730 = 1 ∧ iter 102 52737569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5859730 ↔ P 52737569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5859730 ≠ iter k 52737569 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2543: u = 7 + 2543*8 = 20351, B = 11722258, arrivals 103/84. -/
theorem cell2_arrivals :
    iter 103 11722258 = 1 ∧ iter 84 105500321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11722258 ↔ P 105500321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11722258 ≠ iter k 105500321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2543: u = 11 + 2543*16 = 40699, B = 23442706, arrivals 85/85. -/
theorem cell3_arrivals :
    iter 85 23442706 = 1 ∧ iter 85 210984353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23442706 ↔ P 210984353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 524. -/
theorem cell3_meet : iter 63 23442706 = iter 63 210984353 := by
  decide +kernel
/-- Cell 4 at j = 2543: u = 19 + 2543*32 = 81395, B = 46883602, arrivals 162/119. -/
theorem cell4_arrivals :
    iter 162 46883602 = 1 ∧ iter 119 421952417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46883602 ↔ P 421952417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46883602 ≠ iter k 421952417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2543: u = 3 + 2543*64 = 162755, B = 93746962, arrivals 152/190. -/
theorem cell5_arrivals :
    iter 152 93746962 = 1 ∧ iter 190 843722657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93746962 ↔ P 843722657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 189, value 2. -/
theorem cell5_meet : iter 189 93746962 = iter 189 843722657 := by
  decide +kernel
/-- Cell 6 at j = 2543: u = 99 + 2543*128 = 325603, B = 187547410, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 187547410 = 1 ∧ iter 164 1687926689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187547410 ↔ P 1687926689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 4455614. -/
theorem cell6_meet : iter 26 187547410 = iter 26 1687926689 := by
  decide +kernel
/-- Cell 7 at j = 2543: u = 35 + 2543*256 = 651043, B = 375000850, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 375000850 = 1 ∧ iter 108 3375007649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375000850 ↔ P 3375007649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 84470465. -/
theorem cell7_meet : iter 18 375000850 = iter 18 3375007649 := by
  decide +kernel
/-- Cell 8 at j = 2543: u = 419 + 2543*512 = 1302435, B = 750202642, arrivals 136/166. -/
theorem cell8_arrivals :
    iter 136 750202642 = 1 ∧ iter 166 6751823777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750202642 ↔ P 6751823777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 750202642 = iter 165 6751823777 := by
  decide +kernel
/-- Cell 9 at j = 2543: u = 675 + 2543*1024 = 2604707, B = 1500311314, arrivals 91/91. -/
theorem cell9_arrivals :
    iter 91 1500311314 = 1 ∧ iter 91 13502801825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1500311314 ↔ P 13502801825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 69, value 524. -/
theorem cell9_meet : iter 69 1500311314 = iter 69 13502801825 := by
  decide +kernel
/-- Cell 10 at j = 2543: u = 163 + 2543*2048 = 5208227, B = 2999938834, arrivals 57/141. -/
theorem cell10_arrivals :
    iter 57 2999938834 = 1 ∧ iter 141 26999449505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2999938834 ↔ P 26999449505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 140, value 2. -/
theorem cell10_meet : iter 140 2999938834 = iter 140 26999449505 := by
  decide +kernel
/-- Cell 11 at j = 2543: u = 1187 + 2543*4096 = 10417315, B = 6000373522, arrivals 112/215. -/
theorem cell11_arrivals :
    iter 112 6000373522 = 1 ∧ iter 215 54003361697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6000373522 ↔ P 54003361697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6000373522 ≠ iter k 54003361697 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2543: u = 7331 + 2543*8192 = 20839587, B = 12003602194, arrivals 97/143. -/
theorem cell12_arrivals :
    iter 97 12003602194 = 1 ∧ iter 143 108032419745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12003602194 ↔ P 108032419745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 142, value 2. -/
theorem cell12_meet : iter 142 12003602194 = iter 142 108032419745 := by
  decide +kernel
/-- Cell 13 at j = 2543: u = 3235 + 2543*16384 = 41667747, B = 24000622354, arrivals 217/152. -/
theorem cell13_arrivals :
    iter 217 24000622354 = 1 ∧ iter 152 216005601185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24000622354 ↔ P 216005601185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24000622354 ≠ iter k 216005601185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2543: u = 11427 + 2543*32768 = 83340451, B = 48004099858, arrivals 161/248. -/
theorem cell14_arrivals :
    iter 161 48004099858 = 1 ∧ iter 248 432036898721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48004099858 ↔ P 432036898721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48004099858 ≠ iter k 432036898721 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2543: u = 27811 + 2543*131072 = 333343907, B = 192006090514, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 192006090514 = 1 ∧ iter 163 1728054814625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192006090514 ↔ P 1728054814625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 139, value 692. -/
theorem cell16_meet : iter 139 192006090514 = iter 139 1728054814625 := by
  decide +kernel
/-- Cell 17 at j = 2543: u = 224419 + 2543*262144 = 666856611, B = 384109408018, arrivals 175/183. -/
theorem cell17_arrivals :
    iter 175 384109408018 = 1 ∧ iter 183 3456984672161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384109408018 ↔ P 3456984672161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 384109408018 = iter 182 3456984672161 := by
  decide +kernel
/-- Cell 18 at j = 2543: u = 93347 + 2543*524288 = 1333357731, B = 768014053138, arrivals 157/203. -/
theorem cell18_arrivals :
    iter 157 768014053138 = 1 ∧ iter 203 6912126478241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 768014053138 ↔ P 6912126478241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 768014053138 = iter 202 6912126478241 := by
  decide +kernel
/-- Cell 28 at j = 2543: u = 409824419 + 2543*452984832 = 1152350252195, B = 663753745264402, arrivals 257/257. -/
theorem cell28_arrivals :
    iter 257 663753745264402 = 1 ∧ iter 257 5973783707379617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663753745264402 ↔ P 5973783707379617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 1112516012. -/
theorem cell28_meet : iter 81 663753745264402 = iter 81 5973783707379617 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2543: [1, 2, 4, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5859730 ≠ iter k 52737569 ∧
    iter k 11722258 ≠ iter k 105500321 ∧
    iter k 46883602 ≠ iter k 421952417 ∧
    iter k 6000373522 ≠ iter k 54003361697 ∧
    iter k 24000622354 ≠ iter k 216005601185 ∧
    iter k 48004099858 ≠ iter k 432036898721 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2543
