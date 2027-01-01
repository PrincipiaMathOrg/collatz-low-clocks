set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3673.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3673, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3673 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3673.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3673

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










/-- Cell 0 at j = 3673: u = 0 + 3673*2 = 7346, B = 4231378, arrivals 57/157. -/
theorem cell0_arrivals :
    iter 57 4231378 = 1 ∧ iter 157 38082401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4231378 ↔ P 38082401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4231378 = iter 156 38082401 := by
  decide +kernel
/-- Cell 1 at j = 3673: u = 1 + 3673*4 = 14693, B = 8463250, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8463250 = 1 ∧ iter 120 76169249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8463250 ↔ P 76169249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 77, value 2045. -/
theorem cell1_meet : iter 77 8463250 = iter 77 76169249 := by
  decide +kernel
/-- Cell 2 at j = 3673: u = 7 + 3673*8 = 29391, B = 16929298, arrivals 121/178. -/
theorem cell2_arrivals :
    iter 121 16929298 = 1 ∧ iter 178 152363681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16929298 ↔ P 152363681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16929298 ≠ iter k 152363681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3673: u = 11 + 3673*16 = 58779, B = 33856786, arrivals 179/106. -/
theorem cell3_arrivals :
    iter 179 33856786 = 1 ∧ iter 106 304711073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33856786 ↔ P 304711073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33856786 ≠ iter k 304711073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3673: u = 19 + 3673*32 = 117555, B = 67711762, arrivals 161/91. -/
theorem cell4_arrivals :
    iter 161 67711762 = 1 ∧ iter 91 609405857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67711762 ↔ P 609405857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 160, value 2. -/
theorem cell4_meet : iter 160 67711762 = iter 160 609405857 := by
  decide +kernel
/-- Cell 5 at j = 3673: u = 3 + 3673*64 = 235075, B = 135403282, arrivals 97/162. -/
theorem cell5_arrivals :
    iter 97 135403282 = 1 ∧ iter 162 1218629537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135403282 ↔ P 1218629537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135403282 ≠ iter k 1218629537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3673: u = 99 + 3673*128 = 470243, B = 270860050, arrivals 125/106. -/
theorem cell6_arrivals :
    iter 125 270860050 = 1 ∧ iter 106 2437740449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270860050 ↔ P 2437740449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 270860050 ≠ iter k 2437740449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3673: u = 35 + 3673*256 = 940323, B = 541626130, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 541626130 = 1 ∧ iter 164 4874635169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541626130 ↔ P 4874635169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 81335657. -/
theorem cell7_meet : iter 17 541626130 = iter 17 4874635169 := by
  decide +kernel
/-- Cell 8 at j = 3673: u = 419 + 3673*512 = 1880995, B = 1083453202, arrivals 127/81. -/
theorem cell8_arrivals :
    iter 127 1083453202 = 1 ∧ iter 81 9751078817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1083453202 ↔ P 9751078817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1083453202 = iter 126 9751078817 := by
  decide +kernel
/-- Cell 9 at j = 3673: u = 675 + 3673*1024 = 3761827, B = 2166812434, arrivals 185/128. -/
theorem cell9_arrivals :
    iter 185 2166812434 = 1 ∧ iter 128 19501311905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2166812434 ↔ P 19501311905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2166812434 ≠ iter k 19501311905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3673: u = 163 + 3673*2048 = 7522467, B = 4332941074, arrivals 167/167. -/
theorem cell10_arrivals :
    iter 167 4332941074 = 1 ∧ iter 167 38996469665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4332941074 ↔ P 38996469665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 91, value 418790. -/
theorem cell10_meet : iter 91 4332941074 = iter 91 38996469665 := by
  decide +kernel
/-- Cell 11 at j = 3673: u = 1187 + 3673*4096 = 15045795, B = 8666378002, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 8666378002 = 1 ∧ iter 130 77997402017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8666378002 ↔ P 77997402017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 308834147. -/
theorem cell11_meet : iter 27 8666378002 = iter 27 77997402017 := by
  decide +kernel
/-- Cell 12 at j = 3673: u = 7331 + 3673*8192 = 30096547, B = 17335611154, arrivals 131/188. -/
theorem cell12_arrivals :
    iter 131 17335611154 = 1 ∧ iter 188 156020500385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17335611154 ↔ P 156020500385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17335611154 ≠ iter k 156020500385 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3673: u = 3235 + 3673*16384 = 60181667, B = 34664640274, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 34664640274 = 1 ∧ iter 189 311981762465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34664640274 ↔ P 311981762465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 42, value 27482231. -/
theorem cell13_meet : iter 42 34664640274 = iter 42 311981762465 := by
  decide +kernel
/-- Cell 14 at j = 3673: u = 11427 + 3673*32768 = 120368291, B = 69332135698, arrivals 171/274. -/
theorem cell14_arrivals :
    iter 171 69332135698 = 1 ∧ iter 274 623989221281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69332135698 ↔ P 623989221281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69332135698 ≠ iter k 623989221281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3673: u = 27811 + 3673*131072 = 481455267, B = 277318233874, arrivals 89/173. -/
theorem cell16_arrivals :
    iter 89 277318233874 = 1 ∧ iter 173 2495864104865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277318233874 ↔ P 2495864104865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 277318233874 = iter 172 2495864104865 := by
  decide +kernel
/-- Cell 17 at j = 3673: u = 224419 + 3673*262144 = 963079331, B = 554733694738, arrivals 193/220. -/
theorem cell17_arrivals :
    iter 193 554733694738 = 1 ∧ iter 220 4992603252641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554733694738 ↔ P 4992603252641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 554733694738 ≠ iter k 4992603252641 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3673: u = 93347 + 3673*524288 = 1925803171, B = 1109262626578, arrivals 175/278. -/
theorem cell18_arrivals :
    iter 175 1109262626578 = 1 ∧ iter 278 9983363639201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109262626578 ↔ P 9983363639201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1109262626578 ≠ iter k 9983363639201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3673: u = 409824419 + 3673*452984832 = 1664223112355, B = 958592512716562, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 958592512716562 = 1 ∧ iter 180 8627332614449057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958592512716562 ↔ P 8627332614449057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 200158026068. -/
theorem cell28_meet : iter 36 958592512716562 = iter 36 8627332614449057 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3673: [2, 3, 5, 6, 9, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16929298 ≠ iter k 152363681 ∧
    iter k 33856786 ≠ iter k 304711073 ∧
    iter k 135403282 ≠ iter k 1218629537 ∧
    iter k 270860050 ≠ iter k 2437740449 ∧
    iter k 2166812434 ≠ iter k 19501311905 ∧
    iter k 17335611154 ≠ iter k 156020500385 ∧
    iter k 69332135698 ≠ iter k 623989221281 ∧
    iter k 554733694738 ≠ iter k 4992603252641 ∧
    iter k 1109262626578 ≠ iter k 9983363639201 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3673
