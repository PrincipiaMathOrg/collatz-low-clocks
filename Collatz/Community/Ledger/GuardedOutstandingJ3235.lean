set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3235.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3235, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3235 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3235.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3235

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










/-- Cell 0 at j = 3235: u = 0 + 3235*2 = 6470, B = 3726802, arrivals 60/141. -/
theorem cell0_arrivals :
    iter 60 3726802 = 1 ∧ iter 141 33541217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3726802 ↔ P 33541217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3726802 ≠ iter k 33541217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3235: u = 1 + 3235*4 = 12941, B = 7454098, arrivals 123/96. -/
theorem cell1_arrivals :
    iter 123 7454098 = 1 ∧ iter 96 67086881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7454098 ↔ P 67086881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7454098 ≠ iter k 67086881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3235: u = 7 + 3235*8 = 25887, B = 14910994, arrivals 116/135. -/
theorem cell2_arrivals :
    iter 116 14910994 = 1 ∧ iter 135 134198945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14910994 ↔ P 134198945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14910994 ≠ iter k 134198945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3235: u = 11 + 3235*16 = 51771, B = 29820178, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 29820178 = 1 ∧ iter 125 268381601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29820178 ↔ P 268381601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 43193. -/
theorem cell3_meet : iter 76 29820178 = iter 76 268381601 := by
  decide +kernel
/-- Cell 4 at j = 3235: u = 19 + 3235*32 = 103539, B = 59638546, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 59638546 = 1 ∧ iter 156 536746913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59638546 ↔ P 536746913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 168113. -/
theorem cell4_meet : iter 37 59638546 = iter 37 536746913 := by
  decide +kernel
/-- Cell 5 at j = 3235: u = 3 + 3235*64 = 207043, B = 119256850, arrivals 146/184. -/
theorem cell5_arrivals :
    iter 146 119256850 = 1 ∧ iter 184 1073311649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119256850 ↔ P 1073311649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 183, value 2. -/
theorem cell5_meet : iter 183 119256850 = iter 183 1073311649 := by
  decide +kernel
/-- Cell 6 at j = 3235: u = 99 + 3235*128 = 414179, B = 238567186, arrivals 128/139. -/
theorem cell6_arrivals :
    iter 128 238567186 = 1 ∧ iter 139 2147104673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238567186 ↔ P 2147104673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 238567186 ≠ iter k 2147104673 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3235: u = 35 + 3235*256 = 828195, B = 477040402, arrivals 129/148. -/
theorem cell7_arrivals :
    iter 129 477040402 = 1 ∧ iter 148 4293363617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477040402 ↔ P 4293363617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 477040402 ≠ iter k 4293363617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3235: u = 419 + 3235*512 = 1656739, B = 954281746, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 954281746 = 1 ∧ iter 130 8588535713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954281746 ↔ P 8588535713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 2553383. -/
theorem cell8_meet : iter 45 954281746 = iter 45 8588535713 := by
  decide +kernel
/-- Cell 9 at j = 3235: u = 675 + 3235*1024 = 3313315, B = 1908469522, arrivals 183/131. -/
theorem cell9_arrivals :
    iter 183 1908469522 = 1 ∧ iter 131 17176225697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1908469522 ↔ P 17176225697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 1908469522 = iter 182 17176225697 := by
  decide +kernel
/-- Cell 10 at j = 3235: u = 163 + 3235*2048 = 6625443, B = 3816255250, arrivals 132/265. -/
theorem cell10_arrivals :
    iter 132 3816255250 = 1 ∧ iter 265 34346297249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3816255250 ↔ P 34346297249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3816255250 ≠ iter k 34346297249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3235: u = 1187 + 3235*4096 = 13251747, B = 7633006354, arrivals 125/133. -/
theorem cell11_arrivals :
    iter 125 7633006354 = 1 ∧ iter 133 68697057185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7633006354 ↔ P 68697057185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 132, value 2. -/
theorem cell11_meet : iter 132 7633006354 = iter 132 68697057185 := by
  decide +kernel
/-- Cell 12 at j = 3235: u = 7331 + 3235*8192 = 26508451, B = 15268867858, arrivals 134/134. -/
theorem cell12_arrivals :
    iter 134 15268867858 = 1 ∧ iter 134 137419810721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15268867858 ↔ P 137419810721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 111, value 344. -/
theorem cell12_meet : iter 111 15268867858 = iter 111 137419810721 := by
  decide +kernel
/-- Cell 13 at j = 3235: u = 3235 + 3235*16384 = 53005475, B = 30531153682, arrivals 154/135. -/
theorem cell13_arrivals :
    iter 154 30531153682 = 1 ∧ iter 135 274780383137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30531153682 ↔ P 274780383137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30531153682 ≠ iter k 274780383137 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3235: u = 11427 + 3235*32768 = 106015907, B = 61065162514, arrivals 193/166. -/
theorem cell14_arrivals :
    iter 193 61065162514 = 1 ∧ iter 166 549586462625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61065162514 ↔ P 549586462625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61065162514 ≠ iter k 549586462625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3235: u = 27811 + 3235*131072 = 424045731, B = 244250341138, arrivals 157/157. -/
theorem cell16_arrivals :
    iter 157 244250341138 = 1 ∧ iter 157 2198253070241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244250341138 ↔ P 2198253070241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 725339981. -/
theorem cell16_meet : iter 29 244250341138 = iter 29 2198253070241 := by
  decide +kernel
/-- Cell 17 at j = 3235: u = 224419 + 3235*262144 = 848260259, B = 488597909266, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 488597909266 = 1 ∧ iter 139 4397381183393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488597909266 ↔ P 4397381183393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 64560314. -/
theorem cell17_meet : iter 43 488597909266 = iter 43 4397381183393 := by
  decide +kernel
/-- Cell 18 at j = 3235: u = 93347 + 3235*524288 = 1696165027, B = 976991055634, arrivals 197/143. -/
theorem cell18_arrivals :
    iter 197 976991055634 = 1 ∧ iter 143 8792919500705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976991055634 ↔ P 8792919500705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 976991055634 = iter 196 8792919500705 := by
  decide +kernel
/-- Cell 28 at j = 3235: u = 409824419 + 3235*452984832 = 1465815755939, B = 844309875420946, arrivals 175/202. -/
theorem cell28_arrivals :
    iter 175 844309875420946 = 1 ∧ iter 202 7598788878788513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844309875420946 ↔ P 7598788878788513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 844309875420946 ≠ iter k 7598788878788513 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3235: [0, 1, 2, 6, 7, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3726802 ≠ iter k 33541217 ∧
    iter k 7454098 ≠ iter k 67086881 ∧
    iter k 14910994 ≠ iter k 134198945 ∧
    iter k 238567186 ≠ iter k 2147104673 ∧
    iter k 477040402 ≠ iter k 4293363617 ∧
    iter k 3816255250 ≠ iter k 34346297249 ∧
    iter k 30531153682 ≠ iter k 274780383137 ∧
    iter k 61065162514 ≠ iter k 549586462625 ∧
    iter k 844309875420946 ≠ iter k 7598788878788513 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3235
