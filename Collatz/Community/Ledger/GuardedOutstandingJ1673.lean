set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1673.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1673, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1673 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1673.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1673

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










/-- Cell 0 at j = 1673: u = 0 + 1673*2 = 3346, B = 1927378, arrivals 67/140. -/
theorem cell0_arrivals :
    iter 67 1927378 = 1 ∧ iter 140 17346401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1927378 ↔ P 17346401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1927378 ≠ iter k 17346401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1673: u = 1 + 1673*4 = 6693, B = 3855250, arrivals 160/68. -/
theorem cell1_arrivals :
    iter 160 3855250 = 1 ∧ iter 68 34697249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3855250 ↔ P 34697249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 159, value 2. -/
theorem cell1_meet : iter 159 3855250 = iter 159 34697249 := by
  decide +kernel
/-- Cell 2 at j = 1673: u = 7 + 1673*8 = 13391, B = 7713298, arrivals 58/123. -/
theorem cell2_arrivals :
    iter 58 7713298 = 1 ∧ iter 123 69419681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7713298 ↔ P 69419681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7713298 ≠ iter k 69419681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1673: u = 11 + 1673*16 = 26779, B = 15424786, arrivals 143/86. -/
theorem cell3_arrivals :
    iter 143 15424786 = 1 ∧ iter 86 138823073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15424786 ↔ P 138823073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15424786 ≠ iter k 138823073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1673: u = 19 + 1673*32 = 53555, B = 30847762, arrivals 182/163. -/
theorem cell4_arrivals :
    iter 182 30847762 = 1 ∧ iter 163 277629857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30847762 ↔ P 277629857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 30847762 ≠ iter k 277629857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1673: u = 3 + 1673*64 = 107075, B = 61675282, arrivals 153/145. -/
theorem cell5_arrivals :
    iter 153 61675282 = 1 ∧ iter 145 555077537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61675282 ↔ P 555077537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 61675282 = iter 152 555077537 := by
  decide +kernel
/-- Cell 6 at j = 1673: u = 99 + 1673*128 = 214243, B = 123404050, arrivals 165/57. -/
theorem cell6_arrivals :
    iter 165 123404050 = 1 ∧ iter 57 1110636449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123404050 ↔ P 1110636449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 164, value 2. -/
theorem cell6_meet : iter 164 123404050 = iter 164 1110636449 := by
  decide +kernel
/-- Cell 7 at j = 1673: u = 35 + 1673*256 = 428323, B = 246714130, arrivals 74/74. -/
theorem cell7_arrivals :
    iter 74 246714130 = 1 ∧ iter 74 2220427169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246714130 ↔ P 2220427169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 37048907. -/
theorem cell7_meet : iter 17 246714130 = iter 17 2220427169 := by
  decide +kernel
/-- Cell 8 at j = 1673: u = 419 + 1673*512 = 856995, B = 493629202, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 493629202 = 1 ∧ iter 186 4442662817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493629202 ↔ P 4442662817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 27797996. -/
theorem cell8_meet : iter 20 493629202 = iter 20 4442662817 := by
  decide +kernel
/-- Cell 9 at j = 1673: u = 675 + 1673*1024 = 1713827, B = 987164434, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 987164434 = 1 ∧ iter 122 8884479905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987164434 ↔ P 8884479905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 27795350. -/
theorem cell9_meet : iter 21 987164434 = iter 21 8884479905 := by
  decide +kernel
/-- Cell 10 at j = 1673: u = 163 + 1673*2048 = 3426467, B = 1973645074, arrivals 131/131. -/
theorem cell10_arrivals :
    iter 131 1973645074 = 1 ∧ iter 131 17762805665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1973645074 ↔ P 17762805665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 11. -/
theorem cell10_meet : iter 121 1973645074 = iter 121 17762805665 := by
  decide +kernel
/-- Cell 11 at j = 1673: u = 1187 + 1673*4096 = 6853795, B = 3947786002, arrivals 132/113. -/
theorem cell11_arrivals :
    iter 132 3947786002 = 1 ∧ iter 113 35530074017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3947786002 ↔ P 35530074017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3947786002 ≠ iter k 35530074017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1673: u = 7331 + 1673*8192 = 13712547, B = 7898427154, arrivals 179/179. -/
theorem cell12_arrivals :
    iter 179 7898427154 = 1 ∧ iter 179 71085844385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7898427154 ↔ P 71085844385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 89363. -/
theorem cell12_meet : iter 83 7898427154 = iter 83 71085844385 := by
  decide +kernel
/-- Cell 13 at j = 1673: u = 3235 + 1673*16384 = 27413667, B = 15790272274, arrivals 148/153. -/
theorem cell13_arrivals :
    iter 148 15790272274 = 1 ∧ iter 153 142112450465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15790272274 ↔ P 142112450465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15790272274 ≠ iter k 142112450465 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1673: u = 11427 + 1673*32768 = 54832291, B = 31583399698, arrivals 238/246. -/
theorem cell14_arrivals :
    iter 238 31583399698 = 1 ∧ iter 246 284250597281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31583399698 ↔ P 284250597281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 245, value 2. -/
theorem cell14_meet : iter 245 31583399698 = iter 245 284250597281 := by
  decide +kernel
/-- Cell 16 at j = 1673: u = 27811 + 1673*131072 = 219311267, B = 126323289874, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 126323289874 = 1 ∧ iter 194 1136909608865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126323289874 ↔ P 1136909608865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 4456115. -/
theorem cell16_meet : iter 56 126323289874 = iter 56 1136909608865 := by
  decide +kernel
/-- Cell 17 at j = 1673: u = 224419 + 1673*262144 = 438791331, B = 252743806738, arrivals 165/165. -/
theorem cell17_arrivals :
    iter 165 252743806738 = 1 ∧ iter 165 2274694260641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252743806738 ↔ P 2274694260641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 11132003. -/
theorem cell17_meet : iter 43 252743806738 = iter 43 2274694260641 := by
  decide +kernel
/-- Cell 18 at j = 1673: u = 93347 + 1673*524288 = 877227171, B = 505282850578, arrivals 139/185. -/
theorem cell18_arrivals :
    iter 139 505282850578 = 1 ∧ iter 185 4547545655201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505282850578 ↔ P 4547545655201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 184, value 2. -/
theorem cell18_meet : iter 184 505282850578 = iter 184 4547545655201 := by
  decide +kernel
/-- Cell 28 at j = 1673: u = 409824419 + 1673*452984832 = 758253448355, B = 436753986252562, arrivals 190/190. -/
theorem cell28_arrivals :
    iter 190 436753986252562 = 1 ∧ iter 190 3930785876273057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436753986252562 ↔ P 3930785876273057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 205191030458. -/
theorem cell28_meet : iter 38 436753986252562 = iter 38 3930785876273057 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1673: [0, 2, 3, 4, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1927378 ≠ iter k 17346401 ∧
    iter k 7713298 ≠ iter k 69419681 ∧
    iter k 15424786 ≠ iter k 138823073 ∧
    iter k 30847762 ≠ iter k 277629857 ∧
    iter k 3947786002 ≠ iter k 35530074017 ∧
    iter k 15790272274 ≠ iter k 142112450465 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1673
