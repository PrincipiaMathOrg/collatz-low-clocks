set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 931.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 931, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 931 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 931.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ931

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










/-- Cell 0 at j = 931: u = 0 + 931*2 = 1862, B = 1072594, arrivals 82/136. -/
theorem cell0_arrivals :
    iter 82 1072594 = 1 ∧ iter 136 9653345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072594 ↔ P 9653345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 1072594 = iter 135 9653345 := by
  decide +kernel
/-- Cell 1 at j = 931: u = 1 + 931*4 = 3725, B = 2145682, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 2145682 = 1 ∧ iter 156 19311137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2145682 ↔ P 19311137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 413372. -/
theorem cell1_meet : iter 42 2145682 = iter 42 19311137 := by
  decide +kernel
/-- Cell 2 at j = 931: u = 7 + 931*8 = 7455, B = 4294162, arrivals 157/203. -/
theorem cell2_arrivals :
    iter 157 4294162 = 1 ∧ iter 203 38647457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4294162 ↔ P 38647457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 202, value 2. -/
theorem cell2_meet : iter 202 4294162 = iter 202 38647457 := by
  decide +kernel
/-- Cell 3 at j = 931: u = 11 + 931*16 = 14907, B = 8586514, arrivals 104/150. -/
theorem cell3_arrivals :
    iter 104 8586514 = 1 ∧ iter 150 77278625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8586514 ↔ P 77278625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 149, value 2. -/
theorem cell3_meet : iter 149 8586514 = iter 149 77278625 := by
  decide +kernel
/-- Cell 4 at j = 931: u = 19 + 931*32 = 29811, B = 17171218, arrivals 113/86. -/
theorem cell4_arrivals :
    iter 113 17171218 = 1 ∧ iter 86 154540961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17171218 ↔ P 154540961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 17171218 ≠ iter k 154540961 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 931: u = 3 + 931*64 = 59587, B = 34322194, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 34322194 = 1 ∧ iter 122 308899745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34322194 ↔ P 308899745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 69, value 26183. -/
theorem cell5_meet : iter 69 34322194 = iter 69 308899745 := by
  decide +kernel
/-- Cell 6 at j = 931: u = 99 + 931*128 = 119267, B = 68697874, arrivals 142/161. -/
theorem cell6_arrivals :
    iter 142 68697874 = 1 ∧ iter 161 618280865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68697874 ↔ P 618280865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 68697874 ≠ iter k 618280865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 931: u = 35 + 931*256 = 238371, B = 137301778, arrivals 246/162. -/
theorem cell7_arrivals :
    iter 246 137301778 = 1 ∧ iter 162 1235716001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137301778 ↔ P 1235716001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 245, value 2. -/
theorem cell7_meet : iter 245 137301778 = iter 245 1235716001 := by
  decide +kernel
/-- Cell 8 at j = 931: u = 419 + 931*512 = 477091, B = 274804498, arrivals 163/125. -/
theorem cell8_arrivals :
    iter 163 274804498 = 1 ∧ iter 125 2473240481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274804498 ↔ P 2473240481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 274804498 = iter 162 2473240481 := by
  decide +kernel
/-- Cell 9 at j = 931: u = 675 + 931*1024 = 954019, B = 549515026, arrivals 164/164. -/
theorem cell9_arrivals :
    iter 164 549515026 = 1 ∧ iter 164 4945635233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549515026 ↔ P 4945635233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 65, value 82802. -/
theorem cell9_meet : iter 65 549515026 = iter 65 4945635233 := by
  decide +kernel
/-- Cell 10 at j = 931: u = 163 + 931*2048 = 1906851, B = 1098346258, arrivals 184/184. -/
theorem cell10_arrivals :
    iter 184 1098346258 = 1 ∧ iter 184 9885116321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098346258 ↔ P 9885116321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 38, value 4644119. -/
theorem cell10_meet : iter 38 1098346258 = iter 38 9885116321 := by
  decide +kernel
/-- Cell 11 at j = 931: u = 1187 + 931*4096 = 3814563, B = 2197188370, arrivals 166/128. -/
theorem cell11_arrivals :
    iter 166 2197188370 = 1 ∧ iter 128 19774695329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2197188370 ↔ P 19774695329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 165, value 2. -/
theorem cell11_meet : iter 165 2197188370 = iter 165 19774695329 := by
  decide +kernel
/-- Cell 12 at j = 931: u = 7331 + 931*8192 = 7634083, B = 4397231890, arrivals 110/148. -/
theorem cell12_arrivals :
    iter 110 4397231890 = 1 ∧ iter 148 39575087009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4397231890 ↔ P 39575087009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 147, value 2. -/
theorem cell12_meet : iter 147 4397231890 = iter 147 39575087009 := by
  decide +kernel
/-- Cell 13 at j = 931: u = 3235 + 931*16384 = 15256739, B = 8787881746, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 8787881746 = 1 ∧ iter 168 79090935713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8787881746 ↔ P 79090935713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 619994. -/
theorem cell13_meet : iter 55 8787881746 = iter 55 79090935713 := by
  decide +kernel
/-- Cell 14 at j = 931: u = 11427 + 931*32768 = 30518435, B = 17578618642, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 17578618642 = 1 ∧ iter 131 158207567777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17578618642 ↔ P 158207567777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 44, value 10452287. -/
theorem cell14_meet : iter 44 17578618642 = iter 44 158207567777 := by
  decide +kernel
/-- Cell 16 at j = 931: u = 27811 + 931*131072 = 122055843, B = 70304165650, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 70304165650 = 1 ∧ iter 171 632737490849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70304165650 ↔ P 632737490849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 208779329. -/
theorem cell16_meet : iter 29 70304165650 = iter 29 632737490849 := by
  decide +kernel
/-- Cell 17 at j = 931: u = 224419 + 931*262144 = 244280483, B = 140705558290, arrivals 229/229. -/
theorem cell17_arrivals :
    iter 229 140705558290 = 1 ∧ iter 229 1266350024609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140705558290 ↔ P 1266350024609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 4963457. -/
theorem cell17_meet : iter 56 140705558290 = iter 56 1266350024609 := by
  decide +kernel
/-- Cell 18 at j = 931: u = 93347 + 931*524288 = 488205475, B = 281206353682, arrivals 173/135. -/
theorem cell18_arrivals :
    iter 173 281206353682 = 1 ∧ iter 135 2530857183137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281206353682 ↔ P 2530857183137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 172, value 2. -/
theorem cell18_meet : iter 172 281206353682 = iter 172 2530857183137 := by
  decide +kernel
/-- Cell 28 at j = 931: u = 409824419 + 931*452984832 = 422138703011, B = 243151892934418, arrivals 224/159. -/
theorem cell28_arrivals :
    iter 224 243151892934418 = 1 ∧ iter 159 2188367036409761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243151892934418 ↔ P 2188367036409761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 243151892934418 ≠ iter k 2188367036409761 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 931: [4, 6, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17171218 ≠ iter k 154540961 ∧
    iter k 68697874 ≠ iter k 618280865 ∧
    iter k 243151892934418 ≠ iter k 2188367036409761 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ931
