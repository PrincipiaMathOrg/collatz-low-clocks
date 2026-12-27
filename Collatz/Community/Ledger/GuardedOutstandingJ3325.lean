set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3325.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3325, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3325 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3325.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3325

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










/-- Cell 0 at j = 3325: u = 0 + 3325*2 = 6650, B = 3830482, arrivals 57/136. -/
theorem cell0_arrivals :
    iter 57 3830482 = 1 ∧ iter 136 34474337 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3830482 ↔ P 34474337 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3830482 ≠ iter k 34474337 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3325: u = 1 + 3325*4 = 13301, B = 7661458, arrivals 142/85. -/
theorem cell1_arrivals :
    iter 142 7661458 = 1 ∧ iter 85 68953121 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7661458 ↔ P 68953121 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7661458 ≠ iter k 68953121 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3325: u = 7 + 3325*8 = 26607, B = 15325714, arrivals 86/116. -/
theorem cell2_arrivals :
    iter 86 15325714 = 1 ∧ iter 116 137931425 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15325714 ↔ P 137931425 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 15325714 = iter 115 137931425 := by
  decide +kernel
/-- Cell 3 at j = 3325: u = 11 + 3325*16 = 53211, B = 30649618, arrivals 90/163. -/
theorem cell3_arrivals :
    iter 90 30649618 = 1 ∧ iter 163 275846561 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30649618 ↔ P 275846561 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30649618 ≠ iter k 275846561 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3325: u = 19 + 3325*32 = 106419, B = 61297426, arrivals 145/126. -/
theorem cell4_arrivals :
    iter 145 61297426 = 1 ∧ iter 126 551676833 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61297426 ↔ P 551676833 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61297426 ≠ iter k 551676833 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3325: u = 3 + 3325*64 = 212803, B = 122574610, arrivals 146/138. -/
theorem cell5_arrivals :
    iter 146 122574610 = 1 ∧ iter 138 1103171489 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122574610 ↔ P 1103171489 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 145, value 2. -/
theorem cell5_meet : iter 145 122574610 = iter 145 1103171489 := by
  decide +kernel
/-- Cell 6 at j = 3325: u = 99 + 3325*128 = 425699, B = 245202706, arrivals 166/128. -/
theorem cell6_arrivals :
    iter 166 245202706 = 1 ∧ iter 128 2206824353 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245202706 ↔ P 2206824353 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 245202706 = iter 165 2206824353 := by
  decide +kernel
/-- Cell 7 at j = 3325: u = 35 + 3325*256 = 851235, B = 490311442, arrivals 129/94. -/
theorem cell7_arrivals :
    iter 129 490311442 = 1 ∧ iter 94 4412802977 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490311442 ↔ P 4412802977 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 490311442 ≠ iter k 4412802977 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3325: u = 419 + 3325*512 = 1702819, B = 980823826, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 980823826 = 1 ∧ iter 95 8827414433 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980823826 ↔ P 8827414433 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 15534461. -/
theorem cell8_meet : iter 25 980823826 = iter 25 8827414433 := by
  decide +kernel
/-- Cell 9 at j = 3325: u = 675 + 3325*1024 = 3405475, B = 1961553682, arrivals 150/123. -/
theorem cell9_arrivals :
    iter 150 1961553682 = 1 ∧ iter 123 17653983137 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1961553682 ↔ P 17653983137 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1961553682 ≠ iter k 17653983137 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3325: u = 163 + 3325*2048 = 6809763, B = 3922423570, arrivals 146/254. -/
theorem cell10_arrivals :
    iter 146 3922423570 = 1 ∧ iter 254 35301812129 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3922423570 ↔ P 35301812129 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 253, value 2. -/
theorem cell10_meet : iter 253 3922423570 = iter 253 35301812129 := by
  decide +kernel
/-- Cell 11 at j = 3325: u = 1187 + 3325*4096 = 13620387, B = 7845342994, arrivals 152/171. -/
theorem cell11_arrivals :
    iter 152 7845342994 = 1 ∧ iter 171 70608086945 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7845342994 ↔ P 70608086945 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7845342994 ≠ iter k 70608086945 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3325: u = 7331 + 3325*8192 = 27245731, B = 15693541138, arrivals 96/321. -/
theorem cell12_arrivals :
    iter 96 15693541138 = 1 ∧ iter 321 141241870241 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15693541138 ↔ P 141241870241 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15693541138 ≠ iter k 141241870241 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3325: u = 3235 + 3325*16384 = 54480035, B = 31380500242, arrivals 97/276. -/
theorem cell13_arrivals :
    iter 97 31380500242 = 1 ∧ iter 276 282424502177 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31380500242 ↔ P 282424502177 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31380500242 ≠ iter k 282424502177 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3325: u = 11427 + 3325*32768 = 108965027, B = 62763855634, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 62763855634 = 1 ∧ iter 128 564874700705 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62763855634 ↔ P 564874700705 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 32, value 629056754. -/
theorem cell14_meet : iter 32 62763855634 = iter 32 564874700705 := by
  decide +kernel
/-- Cell 16 at j = 3325: u = 27811 + 3325*131072 = 435842211, B = 251045113618, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 251045113618 = 1 ∧ iter 149 2259406022561 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251045113618 ↔ P 2259406022561 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 73, value 147764. -/
theorem cell16_meet : iter 73 251045113618 = iter 73 2259406022561 := by
  decide +kernel
/-- Cell 17 at j = 3325: u = 224419 + 3325*262144 = 871853219, B = 502187454226, arrivals 101/139. -/
theorem cell17_arrivals :
    iter 101 502187454226 = 1 ∧ iter 139 4519687088033 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502187454226 ↔ P 4519687088033 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 2. -/
theorem cell17_meet : iter 138 502187454226 = iter 138 4519687088033 := by
  decide +kernel
/-- Cell 18 at j = 3325: u = 93347 + 3325*524288 = 1743350947, B = 1004170145554, arrivals 178/254. -/
theorem cell18_arrivals :
    iter 178 1004170145554 = 1 ∧ iter 254 9037531309985 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004170145554 ↔ P 9037531309985 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 253, value 2. -/
theorem cell18_meet : iter 253 1004170145554 = iter 253 9037531309985 := by
  decide +kernel
/-- Cell 28 at j = 3325: u = 409824419 + 3325*452984832 = 1506584390819, B = 867792609111826, arrivals 137/332. -/
theorem cell28_arrivals :
    iter 137 867792609111826 = 1 ∧ iter 332 7810133482006433 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867792609111826 ↔ P 7810133482006433 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 867792609111826 ≠ iter k 7810133482006433 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3325: [0, 1, 3, 4, 7, 9, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3830482 ≠ iter k 34474337 ∧
    iter k 7661458 ≠ iter k 68953121 ∧
    iter k 30649618 ≠ iter k 275846561 ∧
    iter k 61297426 ≠ iter k 551676833 ∧
    iter k 490311442 ≠ iter k 4412802977 ∧
    iter k 1961553682 ≠ iter k 17653983137 ∧
    iter k 7845342994 ≠ iter k 70608086945 ∧
    iter k 15693541138 ≠ iter k 141241870241 ∧
    iter k 31380500242 ≠ iter k 282424502177 ∧
    iter k 867792609111826 ≠ iter k 7810133482006433 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3325
