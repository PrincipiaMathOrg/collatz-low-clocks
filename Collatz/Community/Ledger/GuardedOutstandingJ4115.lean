set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4115.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4115, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4115 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4115.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4115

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










/-- Cell 0 at j = 4115: u = 0 + 4115*2 = 8230, B = 4740562, arrivals 116/173. -/
theorem cell0_arrivals :
    iter 116 4740562 = 1 ∧ iter 173 42665057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4740562 ↔ P 42665057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4740562 ≠ iter k 42665057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4115: u = 1 + 4115*4 = 16461, B = 9481618, arrivals 85/174. -/
theorem cell1_arrivals :
    iter 85 9481618 = 1 ∧ iter 174 85334561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9481618 ↔ P 85334561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9481618 ≠ iter k 85334561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4115: u = 7 + 4115*8 = 32927, B = 18966034, arrivals 91/156. -/
theorem cell2_arrivals :
    iter 91 18966034 = 1 ∧ iter 156 170694305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18966034 ↔ P 170694305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18966034 ≠ iter k 170694305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4115: u = 11 + 4115*16 = 65851, B = 37930258, arrivals 176/187. -/
theorem cell3_arrivals :
    iter 176 37930258 = 1 ∧ iter 187 341372321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37930258 ↔ P 341372321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37930258 ≠ iter k 341372321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4115: u = 19 + 4115*32 = 131699, B = 75858706, arrivals 120/123. -/
theorem cell4_arrivals :
    iter 120 75858706 = 1 ∧ iter 123 682728353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75858706 ↔ P 682728353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75858706 ≠ iter k 682728353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4115: u = 3 + 4115*64 = 263363, B = 151697170, arrivals 178/178. -/
theorem cell5_arrivals :
    iter 178 151697170 = 1 ∧ iter 178 1365274529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151697170 ↔ P 1365274529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 83, value 5150. -/
theorem cell5_meet : iter 83 151697170 = iter 83 1365274529 := by
  decide +kernel
/-- Cell 6 at j = 4115: u = 99 + 4115*128 = 526819, B = 303447826, arrivals 160/160. -/
theorem cell6_arrivals :
    iter 160 303447826 = 1 ∧ iter 160 2731030433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303447826 ↔ P 2731030433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 69, value 77159. -/
theorem cell6_meet : iter 69 303447826 = iter 69 2731030433 := by
  decide +kernel
/-- Cell 7 at j = 4115: u = 35 + 4115*256 = 1053475, B = 606801682, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 606801682 = 1 ∧ iter 180 5461215137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606801682 ↔ P 5461215137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 205026815. -/
theorem cell7_meet : iter 19 606801682 = iter 19 5461215137 := by
  decide +kernel
/-- Cell 8 at j = 4115: u = 419 + 4115*512 = 2107299, B = 1213804306, arrivals 127/97. -/
theorem cell8_arrivals :
    iter 127 1213804306 = 1 ∧ iter 97 10924238753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213804306 ↔ P 10924238753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 126, value 2. -/
theorem cell8_meet : iter 126 1213804306 = iter 126 10924238753 := by
  decide +kernel
/-- Cell 9 at j = 4115: u = 675 + 4115*1024 = 4214435, B = 2427514642, arrivals 109/182. -/
theorem cell9_arrivals :
    iter 109 2427514642 = 1 ∧ iter 182 21847631777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2427514642 ↔ P 21847631777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2427514642 ≠ iter k 21847631777 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4115: u = 163 + 4115*2048 = 8427683, B = 4854345490, arrivals 164/178. -/
theorem cell10_arrivals :
    iter 164 4854345490 = 1 ∧ iter 178 43689109409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4854345490 ↔ P 43689109409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4854345490 = iter 177 43689109409 := by
  decide +kernel
/-- Cell 11 at j = 4115: u = 1187 + 4115*4096 = 16856227, B = 9709186834, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 9709186834 = 1 ∧ iter 184 87382681505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9709186834 ↔ P 87382681505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 79, value 195284. -/
theorem cell11_meet : iter 79 9709186834 = iter 79 87382681505 := by
  decide +kernel
/-- Cell 12 at j = 4115: u = 7331 + 4115*8192 = 33717411, B = 19421228818, arrivals 112/166. -/
theorem cell12_arrivals :
    iter 112 19421228818 = 1 ∧ iter 166 174791059361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19421228818 ↔ P 174791059361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 19421228818 = iter 165 174791059361 := by
  decide +kernel
/-- Cell 13 at j = 4115: u = 3235 + 4115*16384 = 67423395, B = 38835875602, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 38835875602 = 1 ∧ iter 167 349522880417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38835875602 ↔ P 349522880417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 2367280424. -/
theorem cell13_meet : iter 50 38835875602 = iter 50 349522880417 := by
  decide +kernel
/-- Cell 14 at j = 4115: u = 11427 + 4115*32768 = 134851747, B = 77674606354, arrivals 114/187. -/
theorem cell14_arrivals :
    iter 114 77674606354 = 1 ∧ iter 187 699071457185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77674606354 ↔ P 699071457185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77674606354 ≠ iter k 699071457185 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4115: u = 27811 + 4115*131072 = 539389091, B = 310688116498, arrivals 170/100. -/
theorem cell16_arrivals :
    iter 170 310688116498 = 1 ∧ iter 100 2796193048481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310688116498 ↔ P 2796193048481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 310688116498 = iter 169 2796193048481 := by
  decide +kernel
/-- Cell 17 at j = 4115: u = 224419 + 4115*262144 = 1078946979, B = 621473459986, arrivals 106/171. -/
theorem cell17_arrivals :
    iter 106 621473459986 = 1 ∧ iter 171 5593261139873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621473459986 ↔ P 5593261139873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 621473459986 ≠ iter k 5593261139873 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4115: u = 93347 + 4115*524288 = 2157538467, B = 1242742157074, arrivals 134/256. -/
theorem cell18_arrivals :
    iter 134 1242742157074 = 1 ∧ iter 256 11184679413665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1242742157074 ↔ P 11184679413665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 1242742157074 = iter 255 11184679413665 := by
  decide +kernel
/-- Cell 28 at j = 4115: u = 409824419 + 4115*452984832 = 1864442408099, B = 1073918827065106, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1073918827065106 = 1 ∧ iter 177 9665269443585953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1073918827065106 ↔ P 9665269443585953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 88, value 42187331. -/
theorem cell28_meet : iter 88 1073918827065106 = iter 88 9665269443585953 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4115: [0, 1, 2, 3, 4, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4740562 ≠ iter k 42665057 ∧
    iter k 9481618 ≠ iter k 85334561 ∧
    iter k 18966034 ≠ iter k 170694305 ∧
    iter k 37930258 ≠ iter k 341372321 ∧
    iter k 75858706 ≠ iter k 682728353 ∧
    iter k 2427514642 ≠ iter k 21847631777 ∧
    iter k 77674606354 ≠ iter k 699071457185 ∧
    iter k 621473459986 ≠ iter k 5593261139873 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4115
