set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3226.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3226, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3226 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3226.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3226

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










/-- Cell 0 at j = 3226: u = 0 + 3226*2 = 6452, B = 3716434, arrivals 95/106. -/
theorem cell0_arrivals :
    iter 95 3716434 = 1 ∧ iter 106 33447905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3716434 ↔ P 33447905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3716434 ≠ iter k 33447905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3226: u = 1 + 3226*4 = 12905, B = 7433362, arrivals 126/153. -/
theorem cell1_arrivals :
    iter 126 7433362 = 1 ∧ iter 153 66900257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7433362 ↔ P 66900257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7433362 ≠ iter k 66900257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3226: u = 7 + 3226*8 = 25815, B = 14869522, arrivals 116/135. -/
theorem cell2_arrivals :
    iter 116 14869522 = 1 ∧ iter 135 133825697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14869522 ↔ P 133825697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14869522 ≠ iter k 133825697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3226: u = 11 + 3226*16 = 51627, B = 29737234, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 29737234 = 1 ∧ iter 125 267635105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29737234 ↔ P 267635105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 60491. -/
theorem cell3_meet : iter 66 29737234 = iter 66 267635105 := by
  decide +kernel
/-- Cell 4 at j = 3226: u = 19 + 3226*32 = 103251, B = 59472658, arrivals 99/156. -/
theorem cell4_arrivals :
    iter 99 59472658 = 1 ∧ iter 156 535253921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59472658 ↔ P 535253921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59472658 ≠ iter k 535253921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3226: u = 3 + 3226*64 = 206467, B = 118925074, arrivals 100/149. -/
theorem cell5_arrivals :
    iter 100 118925074 = 1 ∧ iter 149 1070325665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118925074 ↔ P 1070325665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118925074 ≠ iter k 1070325665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3226: u = 99 + 3226*128 = 413027, B = 237903634, arrivals 147/212. -/
theorem cell6_arrivals :
    iter 147 237903634 = 1 ∧ iter 212 2141132705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237903634 ↔ P 2141132705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 237903634 ≠ iter k 2141132705 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3226: u = 35 + 3226*256 = 825891, B = 475713298, arrivals 186/148. -/
theorem cell7_arrivals :
    iter 186 475713298 = 1 ∧ iter 148 4281419681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475713298 ↔ P 4281419681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 185, value 2. -/
theorem cell7_meet : iter 185 475713298 = iter 185 4281419681 := by
  decide +kernel
/-- Cell 8 at j = 3226: u = 419 + 3226*512 = 1652131, B = 951627538, arrivals 187/187. -/
theorem cell8_arrivals :
    iter 187 951627538 = 1 ∧ iter 187 8564647841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951627538 ↔ P 8564647841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 79, value 4651082. -/
theorem cell8_meet : iter 79 951627538 = iter 79 8564647841 := by
  decide +kernel
/-- Cell 9 at j = 3226: u = 675 + 3226*1024 = 3304099, B = 1903161106, arrivals 188/104. -/
theorem cell9_arrivals :
    iter 188 1903161106 = 1 ∧ iter 104 17128449953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1903161106 ↔ P 17128449953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 187, value 2. -/
theorem cell9_meet : iter 187 1903161106 = iter 187 17128449953 := by
  decide +kernel
/-- Cell 10 at j = 3226: u = 163 + 3226*2048 = 6607011, B = 3805638418, arrivals 105/151. -/
theorem cell10_arrivals :
    iter 105 3805638418 = 1 ∧ iter 151 34250745761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3805638418 ↔ P 34250745761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3805638418 = iter 150 34250745761 := by
  decide +kernel
/-- Cell 11 at j = 3226: u = 1187 + 3226*4096 = 13214883, B = 7611772690, arrivals 163/152. -/
theorem cell11_arrivals :
    iter 163 7611772690 = 1 ∧ iter 152 68505954209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7611772690 ↔ P 68505954209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7611772690 ≠ iter k 68505954209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3226: u = 7331 + 3226*8192 = 26434723, B = 15226400530, arrivals 137/156. -/
theorem cell12_arrivals :
    iter 137 15226400530 = 1 ∧ iter 156 137037604769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15226400530 ↔ P 137037604769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15226400530 ≠ iter k 137037604769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3226: u = 3235 + 3226*16384 = 52858019, B = 30446219026, arrivals 333/333. -/
theorem cell13_arrivals :
    iter 333 30446219026 = 1 ∧ iter 333 274015971233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30446219026 ↔ P 274015971233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 113, value 1118567. -/
theorem cell13_meet : iter 113 30446219026 = iter 113 274015971233 := by
  decide +kernel
/-- Cell 14 at j = 3226: u = 11427 + 3226*32768 = 105720995, B = 60895293202, arrivals 136/166. -/
theorem cell14_arrivals :
    iter 136 60895293202 = 1 ∧ iter 166 548057638817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60895293202 ↔ P 548057638817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 60895293202 = iter 165 548057638817 := by
  decide +kernel
/-- Cell 16 at j = 3226: u = 27811 + 3226*131072 = 422866083, B = 243570863890, arrivals 222/157. -/
theorem cell16_arrivals :
    iter 222 243570863890 = 1 ∧ iter 157 2192137775009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243570863890 ↔ P 2192137775009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 243570863890 ≠ iter k 2192137775009 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3226: u = 224419 + 3226*262144 = 845900963, B = 487238954770, arrivals 142/196. -/
theorem cell17_arrivals :
    iter 142 487238954770 = 1 ∧ iter 196 4385150592929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487238954770 ↔ P 4385150592929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 487238954770 = iter 195 4385150592929 := by
  decide +kernel
/-- Cell 18 at j = 3226: u = 93347 + 3226*524288 = 1691446435, B = 974273146642, arrivals 143/159. -/
theorem cell18_arrivals :
    iter 143 974273146642 = 1 ∧ iter 159 8768458319777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974273146642 ↔ P 8768458319777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 158, value 2. -/
theorem cell18_meet : iter 158 974273146642 = iter 158 8768458319777 := by
  decide +kernel
/-- Cell 28 at j = 3226: u = 409824419 + 3226*452984832 = 1461738892451, B = 841961602051858, arrivals 351/167. -/
theorem cell28_arrivals :
    iter 351 841961602051858 = 1 ∧ iter 167 7577654418466721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841961602051858 ↔ P 7577654418466721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 350, value 2. -/
theorem cell28_meet : iter 350 841961602051858 = iter 350 7577654418466721 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3226: [0, 1, 2, 4, 5, 6, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3716434 ≠ iter k 33447905 ∧
    iter k 7433362 ≠ iter k 66900257 ∧
    iter k 14869522 ≠ iter k 133825697 ∧
    iter k 59472658 ≠ iter k 535253921 ∧
    iter k 118925074 ≠ iter k 1070325665 ∧
    iter k 237903634 ≠ iter k 2141132705 ∧
    iter k 7611772690 ≠ iter k 68505954209 ∧
    iter k 15226400530 ≠ iter k 137037604769 ∧
    iter k 243570863890 ≠ iter k 2192137775009 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3226
