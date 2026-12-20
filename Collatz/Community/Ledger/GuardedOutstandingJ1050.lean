set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1050.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1050, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1050 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1050.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1050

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










/-- Cell 0 at j = 1050: u = 0 + 1050*2 = 2100, B = 1209682, arrivals 87/133. -/
theorem cell0_arrivals :
    iter 87 1209682 = 1 ∧ iter 133 10887137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209682 ↔ P 10887137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 132, value 2. -/
theorem cell0_meet : iter 132 1209682 = iter 132 10887137 := by
  decide +kernel
/-- Cell 1 at j = 1050: u = 1 + 1050*4 = 4201, B = 2419858, arrivals 153/126. -/
theorem cell1_arrivals :
    iter 153 2419858 = 1 ∧ iter 126 21778721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2419858 ↔ P 21778721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2419858 ≠ iter k 21778721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1050: u = 7 + 1050*8 = 8407, B = 4842514, arrivals 154/116. -/
theorem cell2_arrivals :
    iter 154 4842514 = 1 ∧ iter 116 43582625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4842514 ↔ P 43582625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 4842514 = iter 153 43582625 := by
  decide +kernel
/-- Cell 3 at j = 1050: u = 11 + 1050*16 = 16811, B = 9683218, arrivals 90/90. -/
theorem cell3_arrivals :
    iter 90 9683218 = 1 ∧ iter 90 87148961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9683218 ↔ P 87148961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 2070422. -/
theorem cell3_meet : iter 26 9683218 = iter 26 87148961 := by
  decide +kernel
/-- Cell 4 at j = 1050: u = 19 + 1050*32 = 33619, B = 19364626, arrivals 164/156. -/
theorem cell4_arrivals :
    iter 164 19364626 = 1 ∧ iter 156 174281633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19364626 ↔ P 174281633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 19364626 = iter 163 174281633 := by
  decide +kernel
/-- Cell 5 at j = 1050: u = 3 + 1050*64 = 67203, B = 38709010, arrivals 119/130. -/
theorem cell5_arrivals :
    iter 119 38709010 = 1 ∧ iter 130 348381089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38709010 ↔ P 348381089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 38709010 ≠ iter k 348381089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1050: u = 99 + 1050*128 = 134499, B = 77471506, arrivals 280/120. -/
theorem cell6_arrivals :
    iter 280 77471506 = 1 ∧ iter 120 697243553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77471506 ↔ P 697243553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 279, value 2. -/
theorem cell6_meet : iter 279 77471506 = iter 279 697243553 := by
  decide +kernel
/-- Cell 7 at j = 1050: u = 35 + 1050*256 = 268835, B = 154849042, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 154849042 = 1 ∧ iter 94 1393641377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154849042 ↔ P 1393641377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 73, value 821. -/
theorem cell7_meet : iter 73 154849042 = iter 73 1393641377 := by
  decide +kernel
/-- Cell 8 at j = 1050: u = 419 + 1050*512 = 538019, B = 309899026, arrivals 133/133. -/
theorem cell8_arrivals :
    iter 133 309899026 = 1 ∧ iter 133 2789091233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309899026 ↔ P 2789091233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 596350613. -/
theorem cell8_meet : iter 26 309899026 = iter 26 2789091233 := by
  decide +kernel
/-- Cell 9 at j = 1050: u = 675 + 1050*1024 = 1075875, B = 619704082, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 619704082 = 1 ∧ iter 123 5577336737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 619704082 ↔ P 5577336737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 51, value 2098595. -/
theorem cell9_meet : iter 51 619704082 = iter 51 5577336737 := by
  decide +kernel
/-- Cell 10 at j = 1050: u = 163 + 1050*2048 = 2150563, B = 1238724370, arrivals 62/143. -/
theorem cell10_arrivals :
    iter 62 1238724370 = 1 ∧ iter 143 11148519329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1238724370 ↔ P 11148519329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1238724370 ≠ iter k 11148519329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1050: u = 1187 + 1050*4096 = 4301987, B = 2477944594, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 2477944594 = 1 ∧ iter 109 22301501345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2477944594 ↔ P 22301501345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 10477451. -/
theorem cell11_meet : iter 38 2477944594 = iter 38 22301501345 := by
  decide +kernel
/-- Cell 12 at j = 1050: u = 7331 + 1050*8192 = 8608931, B = 4958744338, arrivals 64/156. -/
theorem cell12_arrivals :
    iter 64 4958744338 = 1 ∧ iter 156 44628699041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4958744338 ↔ P 44628699041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 4958744338 = iter 155 44628699041 := by
  decide +kernel
/-- Cell 13 at j = 1050: u = 3235 + 1050*16384 = 17206435, B = 9910906642, arrivals 127/203. -/
theorem cell13_arrivals :
    iter 127 9910906642 = 1 ∧ iter 203 89198159777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9910906642 ↔ P 89198159777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 9910906642 = iter 202 89198159777 := by
  decide +kernel
/-- Cell 14 at j = 1050: u = 11427 + 1050*32768 = 34417827, B = 19824668434, arrivals 231/250. -/
theorem cell14_arrivals :
    iter 231 19824668434 = 1 ∧ iter 250 178422015905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19824668434 ↔ P 178422015905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 19824668434 ≠ iter k 178422015905 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1050: u = 27811 + 1050*131072 = 137653411, B = 79288364818, arrivals 103/130. -/
theorem cell16_arrivals :
    iter 103 79288364818 = 1 ∧ iter 130 713595283361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79288364818 ↔ P 713595283361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 79288364818 ≠ iter k 713595283361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1050: u = 224419 + 1050*262144 = 275475619, B = 158673956626, arrivals 291/161. -/
theorem cell17_arrivals :
    iter 291 158673956626 = 1 ∧ iter 161 1428065609633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158673956626 ↔ P 1428065609633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 290, value 2. -/
theorem cell17_meet : iter 290 158673956626 = iter 290 1428065609633 := by
  decide +kernel
/-- Cell 18 at j = 1050: u = 93347 + 1050*524288 = 550595747, B = 317143150354, arrivals 105/151. -/
theorem cell18_arrivals :
    iter 105 317143150354 = 1 ∧ iter 151 2854288353185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 317143150354 ↔ P 2854288353185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 150, value 2. -/
theorem cell18_meet : iter 150 317143150354 = iter 150 2854288353185 := by
  decide +kernel
/-- Cell 28 at j = 1050: u = 409824419 + 1050*452984832 = 476043898019, B = 274201285259026, arrivals 297/221. -/
theorem cell28_arrivals :
    iter 297 274201285259026 = 1 ∧ iter 221 2467811567331233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274201285259026 ↔ P 2467811567331233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 296, value 2. -/
theorem cell28_meet : iter 296 274201285259026 = iter 296 2467811567331233 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1050: [1, 5, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2419858 ≠ iter k 21778721 ∧
    iter k 38709010 ≠ iter k 348381089 ∧
    iter k 1238724370 ≠ iter k 11148519329 ∧
    iter k 19824668434 ≠ iter k 178422015905 ∧
    iter k 79288364818 ≠ iter k 713595283361 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1050
