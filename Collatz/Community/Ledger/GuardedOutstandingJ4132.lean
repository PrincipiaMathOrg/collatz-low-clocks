set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4132.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4132, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4132 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4132.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4132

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










/-- Cell 0 at j = 4132: u = 0 + 4132*2 = 8264, B = 4760146, arrivals 116/108. -/
theorem cell0_arrivals :
    iter 116 4760146 = 1 ∧ iter 108 42841313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4760146 ↔ P 42841313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 4760146 = iter 115 42841313 := by
  decide +kernel
/-- Cell 1 at j = 4132: u = 1 + 4132*4 = 16529, B = 9520786, arrivals 109/117. -/
theorem cell1_arrivals :
    iter 109 9520786 = 1 ∧ iter 117 85687073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9520786 ↔ P 85687073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 116, value 2. -/
theorem cell1_meet : iter 116 9520786 = iter 116 85687073 := by
  decide +kernel
/-- Cell 2 at j = 4132: u = 7 + 4132*8 = 33063, B = 19044370, arrivals 175/175. -/
theorem cell2_arrivals :
    iter 175 19044370 = 1 ∧ iter 175 171399329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19044370 ↔ P 171399329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 98, value 389. -/
theorem cell2_meet : iter 98 19044370 = iter 98 171399329 := by
  decide +kernel
/-- Cell 3 at j = 4132: u = 11 + 4132*16 = 66123, B = 38086930, arrivals 138/176. -/
theorem cell3_arrivals :
    iter 138 38086930 = 1 ∧ iter 176 342782369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38086930 ↔ P 342782369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 175, value 2. -/
theorem cell3_meet : iter 175 38086930 = iter 175 342782369 := by
  decide +kernel
/-- Cell 4 at j = 4132: u = 19 + 4132*32 = 132243, B = 76172050, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 76172050 = 1 ∧ iter 120 685548449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76172050 ↔ P 685548449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 9651413. -/
theorem cell4_meet : iter 22 76172050 = iter 22 685548449 := by
  decide +kernel
/-- Cell 5 at j = 4132: u = 3 + 4132*64 = 264451, B = 152323858, arrivals 121/178. -/
theorem cell5_arrivals :
    iter 121 152323858 = 1 ∧ iter 178 1370914721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152323858 ↔ P 1370914721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 152323858 ≠ iter k 1370914721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4132: u = 99 + 4132*128 = 528995, B = 304701202, arrivals 90/179. -/
theorem cell6_arrivals :
    iter 90 304701202 = 1 ∧ iter 179 2742310817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304701202 ↔ P 2742310817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 304701202 ≠ iter k 2742310817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4132: u = 35 + 4132*256 = 1057827, B = 609308434, arrivals 180/180. -/
theorem cell7_arrivals :
    iter 180 609308434 = 1 ∧ iter 180 5483775905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609308434 ↔ P 5483775905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 60999644. -/
theorem cell7_meet : iter 16 609308434 = iter 16 5483775905 := by
  decide +kernel
/-- Cell 8 at j = 4132: u = 419 + 4132*512 = 2116003, B = 1218817810, arrivals 92/78. -/
theorem cell8_arrivals :
    iter 92 1218817810 = 1 ∧ iter 78 10969360289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218817810 ↔ P 10969360289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 91, value 2. -/
theorem cell8_meet : iter 91 1218817810 = iter 91 10969360289 := by
  decide +kernel
/-- Cell 9 at j = 4132: u = 675 + 4132*1024 = 4231843, B = 2437541650, arrivals 274/182. -/
theorem cell9_arrivals :
    iter 274 2437541650 = 1 ∧ iter 182 21937874849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2437541650 ↔ P 21937874849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 273, value 2. -/
theorem cell9_meet : iter 273 2437541650 = iter 273 21937874849 := by
  decide +kernel
/-- Cell 10 at j = 4132: u = 163 + 4132*2048 = 8462499, B = 4874399506, arrivals 164/183. -/
theorem cell10_arrivals :
    iter 164 4874399506 = 1 ∧ iter 183 43869595553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4874399506 ↔ P 43869595553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4874399506 ≠ iter k 43869595553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4132: u = 1187 + 4132*4096 = 16925859, B = 9749294866, arrivals 165/165. -/
theorem cell11_arrivals :
    iter 165 9749294866 = 1 ∧ iter 165 87743653793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9749294866 ↔ P 87743653793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 154411049. -/
theorem cell11_meet : iter 25 9749294866 = iter 25 87743653793 := by
  decide +kernel
/-- Cell 12 at j = 4132: u = 7331 + 4132*8192 = 33856675, B = 19501444882, arrivals 112/185. -/
theorem cell12_arrivals :
    iter 112 19501444882 = 1 ∧ iter 185 175513003937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19501444882 ↔ P 175513003937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19501444882 ≠ iter k 175513003937 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4132: u = 3235 + 4132*16384 = 67701923, B = 38996307730, arrivals 167/270. -/
theorem cell13_arrivals :
    iter 167 38996307730 = 1 ∧ iter 270 350966769569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38996307730 ↔ P 350966769569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38996307730 ≠ iter k 350966769569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4132: u = 11427 + 4132*32768 = 135408803, B = 77995470610, arrivals 168/187. -/
theorem cell14_arrivals :
    iter 168 77995470610 = 1 ∧ iter 187 701959235489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77995470610 ↔ P 701959235489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77995470610 ≠ iter k 701959235489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4132: u = 27811 + 4132*131072 = 541617315, B = 311971573522, arrivals 170/254. -/
theorem cell16_arrivals :
    iter 170 311971573522 = 1 ∧ iter 254 2807744161697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311971573522 ↔ P 2807744161697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 253, value 2. -/
theorem cell16_meet : iter 253 311971573522 = iter 253 2807744161697 := by
  decide +kernel
/-- Cell 17 at j = 4132: u = 224419 + 4132*262144 = 1083403427, B = 624040374034, arrivals 87/190. -/
theorem cell17_arrivals :
    iter 87 624040374034 = 1 ∧ iter 190 5616363366305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624040374034 ↔ P 5616363366305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 624040374034 ≠ iter k 5616363366305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4132: u = 93347 + 4132*524288 = 2166451363, B = 1247875985170, arrivals 202/172. -/
theorem cell18_arrivals :
    iter 202 1247875985170 = 1 ∧ iter 172 11230883866529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1247875985170 ↔ P 11230883866529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1247875985170 = iter 201 11230883866529 := by
  decide +kernel
/-- Cell 28 at j = 4132: u = 409824419 + 4132*452984832 = 1872143150243, B = 1078354454540050, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1078354454540050 = 1 ∧ iter 177 9705190090860449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1078354454540050 ↔ P 9705190090860449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 961787958932. -/
theorem cell28_meet : iter 45 1078354454540050 = iter 45 9705190090860449 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4132: [5, 6, 10, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 152323858 ≠ iter k 1370914721 ∧
    iter k 304701202 ≠ iter k 2742310817 ∧
    iter k 4874399506 ≠ iter k 43869595553 ∧
    iter k 19501444882 ≠ iter k 175513003937 ∧
    iter k 38996307730 ≠ iter k 350966769569 ∧
    iter k 77995470610 ≠ iter k 701959235489 ∧
    iter k 624040374034 ≠ iter k 5616363366305 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4132
