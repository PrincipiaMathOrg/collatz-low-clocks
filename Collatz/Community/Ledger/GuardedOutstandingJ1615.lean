set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1615.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1615, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1615 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1615.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1615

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










/-- Cell 0 at j = 1615: u = 0 + 1615*2 = 3230, B = 1860562, arrivals 151/94. -/
theorem cell0_arrivals :
    iter 151 1860562 = 1 ∧ iter 94 16745057 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1860562 ↔ P 16745057 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1860562 ≠ iter k 16745057 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1615: u = 1 + 1615*4 = 6461, B = 3721618, arrivals 60/95. -/
theorem cell1_arrivals :
    iter 60 3721618 = 1 ∧ iter 95 33494561 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3721618 ↔ P 33494561 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3721618 ≠ iter k 33494561 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1615: u = 7 + 1615*8 = 12927, B = 7446034, arrivals 77/96. -/
theorem cell2_arrivals :
    iter 77 7446034 = 1 ∧ iter 96 67014305 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7446034 ↔ P 67014305 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7446034 ≠ iter k 67014305 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1615: u = 11 + 1615*16 = 25851, B = 14890258, arrivals 116/97. -/
theorem cell3_arrivals :
    iter 116 14890258 = 1 ∧ iter 97 134012321 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14890258 ↔ P 134012321 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14890258 ≠ iter k 134012321 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1615: u = 19 + 1615*32 = 51699, B = 29778706, arrivals 98/79. -/
theorem cell4_arrivals :
    iter 98 29778706 = 1 ∧ iter 79 268008353 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29778706 ↔ P 268008353 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 29778706 ≠ iter k 268008353 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1615: u = 3 + 1615*64 = 103363, B = 59537170, arrivals 156/164. -/
theorem cell5_arrivals :
    iter 156 59537170 = 1 ∧ iter 164 535834529 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59537170 ↔ P 535834529 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 163, value 2. -/
theorem cell5_meet : iter 163 59537170 = iter 163 535834529 := by
  decide +kernel
/-- Cell 6 at j = 1615: u = 99 + 1615*128 = 206819, B = 119127826, arrivals 176/157. -/
theorem cell6_arrivals :
    iter 176 119127826 = 1 ∧ iter 157 1072150433 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119127826 ↔ P 1072150433 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 119127826 ≠ iter k 1072150433 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1615: u = 35 + 1615*256 = 413475, B = 238161682, arrivals 158/158. -/
theorem cell7_arrivals :
    iter 158 238161682 = 1 ∧ iter 158 2143455137 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238161682 ↔ P 2143455137 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 53646887. -/
theorem cell7_meet : iter 18 238161682 = iter 18 2143455137 := by
  decide +kernel
/-- Cell 8 at j = 1615: u = 419 + 1615*512 = 827299, B = 476524306, arrivals 167/205. -/
theorem cell8_arrivals :
    iter 167 476524306 = 1 ∧ iter 205 4288718753 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476524306 ↔ P 4288718753 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 204, value 2. -/
theorem cell8_meet : iter 204 476524306 = iter 204 4288718753 := by
  decide +kernel
/-- Cell 9 at j = 1615: u = 675 + 1615*1024 = 1654435, B = 952954642, arrivals 160/84. -/
theorem cell9_arrivals :
    iter 160 952954642 = 1 ∧ iter 84 8576591777 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 952954642 ↔ P 8576591777 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 159, value 2. -/
theorem cell9_meet : iter 159 952954642 = iter 159 8576591777 := by
  decide +kernel
/-- Cell 10 at j = 1615: u = 163 + 1615*2048 = 3307683, B = 1905225490, arrivals 85/142. -/
theorem cell10_arrivals :
    iter 85 1905225490 = 1 ∧ iter 142 17147029409 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1905225490 ↔ P 17147029409 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1905225490 ≠ iter k 17147029409 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1615: u = 1187 + 1615*4096 = 6616227, B = 3810946834, arrivals 105/143. -/
theorem cell11_arrivals :
    iter 105 3810946834 = 1 ∧ iter 143 34298521505 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3810946834 ↔ P 34298521505 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 3810946834 = iter 142 34298521505 := by
  decide +kernel
/-- Cell 12 at j = 1615: u = 7331 + 1615*8192 = 13237411, B = 7624748818, arrivals 171/144. -/
theorem cell12_arrivals :
    iter 171 7624748818 = 1 ∧ iter 144 68622739361 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7624748818 ↔ P 68622739361 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7624748818 ≠ iter k 68622739361 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1615: u = 3235 + 1615*16384 = 26463395, B = 15242915602, arrivals 229/172. -/
theorem cell13_arrivals :
    iter 229 15242915602 = 1 ∧ iter 172 137186240417 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15242915602 ↔ P 137186240417 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15242915602 ≠ iter k 137186240417 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1615: u = 11427 + 1615*32768 = 52931747, B = 30488686354, arrivals 230/146. -/
theorem cell14_arrivals :
    iter 230 30488686354 = 1 ∧ iter 146 274398177185 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30488686354 ↔ P 274398177185 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 229, value 2. -/
theorem cell14_meet : iter 229 30488686354 = iter 229 274398177185 := by
  decide +kernel
/-- Cell 16 at j = 1615: u = 27811 + 1615*131072 = 211709091, B = 121944436498, arrivals 167/167. -/
theorem cell16_arrivals :
    iter 167 121944436498 = 1 ∧ iter 167 1097499928481 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121944436498 ↔ P 1097499928481 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 67899989. -/
theorem cell16_meet : iter 33 121944436498 = iter 33 1097499928481 := by
  decide +kernel
/-- Cell 17 at j = 1615: u = 224419 + 1615*262144 = 423586979, B = 243986099986, arrivals 114/176. -/
theorem cell17_arrivals :
    iter 114 243986099986 = 1 ∧ iter 176 2195874899873 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243986099986 ↔ P 2195874899873 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 243986099986 = iter 175 2195874899873 := by
  decide +kernel
/-- Cell 18 at j = 1615: u = 93347 + 1615*524288 = 846818467, B = 487767437074, arrivals 139/139. -/
theorem cell18_arrivals :
    iter 139 487767437074 = 1 ∧ iter 139 4389906933665 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487767437074 ↔ P 4389906933665 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 81, value 90839. -/
theorem cell18_meet : iter 81 487767437074 = iter 81 4389906933665 := by
  decide +kernel
/-- Cell 28 at j = 1615: u = 409824419 + 1615*452984832 = 731980328099, B = 421620668985106, arrivals 201/201. -/
theorem cell28_arrivals :
    iter 201 421620668985106 = 1 ∧ iter 201 3794586020865953 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421620668985106 ↔ P 3794586020865953 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 279181181. -/
theorem cell28_meet : iter 76 421620668985106 = iter 76 3794586020865953 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1615: [0, 1, 2, 3, 4, 6, 10, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1860562 ≠ iter k 16745057 ∧
    iter k 3721618 ≠ iter k 33494561 ∧
    iter k 7446034 ≠ iter k 67014305 ∧
    iter k 14890258 ≠ iter k 134012321 ∧
    iter k 29778706 ≠ iter k 268008353 ∧
    iter k 119127826 ≠ iter k 1072150433 ∧
    iter k 1905225490 ≠ iter k 17147029409 ∧
    iter k 7624748818 ≠ iter k 68622739361 ∧
    iter k 15242915602 ≠ iter k 137186240417 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1615
