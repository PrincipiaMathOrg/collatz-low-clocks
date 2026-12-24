set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1489.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1489, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1489 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1489.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1489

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










/-- Cell 0 at j = 1489: u = 0 + 1489*2 = 2978, B = 1715410, arrivals 54/181. -/
theorem cell0_arrivals :
    iter 54 1715410 = 1 ∧ iter 181 15438689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1715410 ↔ P 15438689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1715410 ≠ iter k 15438689 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1489: u = 1 + 1489*4 = 5957, B = 3431314, arrivals 155/87. -/
theorem cell1_arrivals :
    iter 155 3431314 = 1 ∧ iter 87 30881825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3431314 ↔ P 30881825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3431314 = iter 154 30881825 := by
  decide +kernel
/-- Cell 2 at j = 1489: u = 7 + 1489*8 = 11919, B = 6865426, arrivals 80/145. -/
theorem cell2_arrivals :
    iter 80 6865426 = 1 ∧ iter 145 61788833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6865426 ↔ P 61788833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6865426 ≠ iter k 61788833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1489: u = 11 + 1489*16 = 23835, B = 13729042, arrivals 165/173. -/
theorem cell3_arrivals :
    iter 165 13729042 = 1 ∧ iter 173 123561377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13729042 ↔ P 123561377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 172, value 2. -/
theorem cell3_meet : iter 172 13729042 = iter 172 123561377 := by
  decide +kernel
/-- Cell 4 at j = 1489: u = 19 + 1489*32 = 47667, B = 27456274, arrivals 128/158. -/
theorem cell4_arrivals :
    iter 128 27456274 = 1 ∧ iter 158 247106465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27456274 ↔ P 247106465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 27456274 = iter 157 247106465 := by
  decide +kernel
/-- Cell 5 at j = 1489: u = 3 + 1489*64 = 95299, B = 54892306, arrivals 167/129. -/
theorem cell5_arrivals :
    iter 167 54892306 = 1 ∧ iter 129 494030753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54892306 ↔ P 494030753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 166, value 2. -/
theorem cell5_meet : iter 166 54892306 = iter 166 494030753 := by
  decide +kernel
/-- Cell 6 at j = 1489: u = 99 + 1489*128 = 190691, B = 109838098, arrivals 179/84. -/
theorem cell6_arrivals :
    iter 179 109838098 = 1 ∧ iter 84 988542881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109838098 ↔ P 988542881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 109838098 ≠ iter k 988542881 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1489: u = 35 + 1489*256 = 381219, B = 219582226, arrivals 226/226. -/
theorem cell7_arrivals :
    iter 226 219582226 = 1 ∧ iter 226 1976240033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219582226 ↔ P 1976240033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 32974526. -/
theorem cell7_meet : iter 17 219582226 = iter 17 1976240033 := by
  decide +kernel
/-- Cell 8 at j = 1489: u = 419 + 1489*512 = 762787, B = 439365394, arrivals 178/216. -/
theorem cell8_arrivals :
    iter 178 439365394 = 1 ∧ iter 216 3954288545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439365394 ↔ P 3954288545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 215, value 2. -/
theorem cell8_meet : iter 215 439365394 = iter 215 3954288545 := by
  decide +kernel
/-- Cell 9 at j = 1489: u = 675 + 1489*1024 = 1525411, B = 878636818, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 878636818 = 1 ∧ iter 95 7907731361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 878636818 ↔ P 7907731361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 3913877. -/
theorem cell9_meet : iter 30 878636818 = iter 30 7907731361 := by
  decide +kernel
/-- Cell 10 at j = 1489: u = 163 + 1489*2048 = 3049635, B = 1756589842, arrivals 161/118. -/
theorem cell10_arrivals :
    iter 161 1756589842 = 1 ∧ iter 118 15809308577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1756589842 ↔ P 15809308577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1756589842 ≠ iter k 15809308577 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1489: u = 1187 + 1489*4096 = 6100131, B = 3513675538, arrivals 238/238. -/
theorem cell11_arrivals :
    iter 238 3513675538 = 1 ∧ iter 238 31623079841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3513675538 ↔ P 31623079841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 6267719. -/
theorem cell11_meet : iter 44 3513675538 = iter 44 31623079841 := by
  decide +kernel
/-- Cell 12 at j = 1489: u = 7331 + 1489*8192 = 12205219, B = 7030206226, arrivals 82/136. -/
theorem cell12_arrivals :
    iter 82 7030206226 = 1 ∧ iter 136 63271856033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7030206226 ↔ P 63271856033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 135, value 2. -/
theorem cell12_meet : iter 135 7030206226 = iter 135 63271856033 := by
  decide +kernel
/-- Cell 13 at j = 1489: u = 3235 + 1489*16384 = 24399011, B = 14053830418, arrivals 278/183. -/
theorem cell13_arrivals :
    iter 278 14053830418 = 1 ∧ iter 183 126484473761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14053830418 ↔ P 126484473761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14053830418 ≠ iter k 126484473761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1489: u = 11427 + 1489*32768 = 48802979, B = 28110515986, arrivals 241/100. -/
theorem cell14_arrivals :
    iter 241 28110515986 = 1 ∧ iter 100 252994643873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28110515986 ↔ P 252994643873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28110515986 ≠ iter k 252994643873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1489: u = 27811 + 1489*131072 = 195194019, B = 112431755026, arrivals 186/151. -/
theorem cell16_arrivals :
    iter 186 112431755026 = 1 ∧ iter 151 1011885795233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112431755026 ↔ P 1011885795233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 112431755026 ≠ iter k 1011885795233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1489: u = 224419 + 1489*262144 = 390556835, B = 224960737042, arrivals 103/141. -/
theorem cell17_arrivals :
    iter 103 224960737042 = 1 ∧ iter 141 2024646633377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224960737042 ↔ P 2024646633377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 140, value 2. -/
theorem cell17_meet : iter 140 224960737042 = iter 140 2024646633377 := by
  decide +kernel
/-- Cell 18 at j = 1489: u = 93347 + 1489*524288 = 780758179, B = 449716711186, arrivals 142/142. -/
theorem cell18_arrivals :
    iter 142 449716711186 = 1 ∧ iter 142 4047450400673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449716711186 ↔ P 4047450400673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 60, value 8923484. -/
theorem cell18_meet : iter 60 449716711186 = iter 60 4047450400673 := by
  decide +kernel
/-- Cell 28 at j = 1489: u = 409824419 + 1489*452984832 = 674904239267, B = 388744841817874, arrivals 185/177. -/
theorem cell28_arrivals :
    iter 185 388744841817874 = 1 ∧ iter 177 3498703576360865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388744841817874 ↔ P 3498703576360865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 184, value 2. -/
theorem cell28_meet : iter 184 388744841817874 = iter 184 3498703576360865 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1489: [0, 2, 6, 10, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1715410 ≠ iter k 15438689 ∧
    iter k 6865426 ≠ iter k 61788833 ∧
    iter k 109838098 ≠ iter k 988542881 ∧
    iter k 1756589842 ≠ iter k 15809308577 ∧
    iter k 14053830418 ≠ iter k 126484473761 ∧
    iter k 28110515986 ≠ iter k 252994643873 ∧
    iter k 112431755026 ≠ iter k 1011885795233 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1489
