set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 250.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 250, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 250 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 250.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ250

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










/-- Cell 0 at j = 250: u = 0 + 250*2 = 500, B = 288082, arrivals 66/115. -/
theorem cell0_arrivals :
    iter 66 288082 = 1 ∧ iter 115 2592737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288082 ↔ P 2592737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 288082 ≠ iter k 2592737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 250: u = 1 + 250*4 = 1001, B = 576658, arrivals 116/67. -/
theorem cell1_arrivals :
    iter 116 576658 = 1 ∧ iter 67 5189921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576658 ↔ P 5189921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 576658 ≠ iter k 5189921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 250: u = 7 + 250*8 = 2007, B = 1156114, arrivals 125/87. -/
theorem cell2_arrivals :
    iter 125 1156114 = 1 ∧ iter 87 10405025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156114 ↔ P 10405025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 124, value 2. -/
theorem cell2_meet : iter 124 1156114 = iter 124 10405025 := by
  decide +kernel
/-- Cell 3 at j = 250: u = 11 + 250*16 = 4011, B = 2310418, arrivals 53/153. -/
theorem cell3_arrivals :
    iter 53 2310418 = 1 ∧ iter 153 20793761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2310418 ↔ P 20793761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 2310418 = iter 152 20793761 := by
  decide +kernel
/-- Cell 4 at j = 250: u = 19 + 250*32 = 8019, B = 4619026, arrivals 73/54. -/
theorem cell4_arrivals :
    iter 73 4619026 = 1 ∧ iter 54 41571233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4619026 ↔ P 41571233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4619026 ≠ iter k 41571233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 250: u = 3 + 250*64 = 16003, B = 9217810, arrivals 71/185. -/
theorem cell5_arrivals :
    iter 71 9217810 = 1 ∧ iter 185 82960289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9217810 ↔ P 82960289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 184, value 2. -/
theorem cell5_meet : iter 184 9217810 = iter 184 82960289 := by
  decide +kernel
/-- Cell 6 at j = 250: u = 99 + 250*128 = 32099, B = 18489106, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 18489106 = 1 ∧ iter 110 166401953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18489106 ↔ P 166401953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 86, value 236. -/
theorem cell6_meet : iter 86 18489106 = iter 86 166401953 := by
  decide +kernel
/-- Cell 7 at j = 250: u = 35 + 250*256 = 64035, B = 36884242, arrivals 168/122. -/
theorem cell7_arrivals :
    iter 168 36884242 = 1 ∧ iter 122 331958177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36884242 ↔ P 331958177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 167, value 2. -/
theorem cell7_meet : iter 167 36884242 = iter 167 331958177 := by
  decide +kernel
/-- Cell 8 at j = 250: u = 419 + 250*512 = 128419, B = 73969426, arrivals 93/93. -/
theorem cell8_arrivals :
    iter 93 73969426 = 1 ∧ iter 93 665724833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73969426 ↔ P 665724833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 28116983. -/
theorem cell8_meet : iter 22 73969426 = iter 22 665724833 := by
  decide +kernel
/-- Cell 9 at j = 250: u = 675 + 250*1024 = 256675, B = 147844882, arrivals 113/94. -/
theorem cell9_arrivals :
    iter 113 147844882 = 1 ∧ iter 94 1330603937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147844882 ↔ P 1330603937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 147844882 ≠ iter k 1330603937 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 250: u = 163 + 250*2048 = 512163, B = 295005970, arrivals 133/171. -/
theorem cell10_arrivals :
    iter 133 295005970 = 1 ∧ iter 171 2655053729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295005970 ↔ P 2655053729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 295005970 = iter 170 2655053729 := by
  decide +kernel
/-- Cell 11 at j = 250: u = 1187 + 250*4096 = 1025187, B = 590507794, arrivals 218/218. -/
theorem cell11_arrivals :
    iter 218 590507794 = 1 ∧ iter 218 5314570145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590507794 ↔ P 5314570145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 7891229. -/
theorem cell11_meet : iter 30 590507794 = iter 30 5314570145 := by
  decide +kernel
/-- Cell 12 at j = 250: u = 7331 + 250*8192 = 2055331, B = 1183870738, arrivals 97/97. -/
theorem cell12_arrivals :
    iter 97 1183870738 = 1 ∧ iter 97 10654836641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1183870738 ↔ P 10654836641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 81, value 74. -/
theorem cell12_meet : iter 81 1183870738 = iter 81 10654836641 := by
  decide +kernel
/-- Cell 13 at j = 250: u = 3235 + 250*16384 = 4099235, B = 2361159442, arrivals 201/147. -/
theorem cell13_arrivals :
    iter 201 2361159442 = 1 ∧ iter 147 21250434977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2361159442 ↔ P 21250434977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 2361159442 = iter 200 21250434977 := by
  decide +kernel
/-- Cell 14 at j = 250: u = 11427 + 250*32768 = 8203427, B = 4725174034, arrivals 221/167. -/
theorem cell14_arrivals :
    iter 221 4725174034 = 1 ∧ iter 167 42526566305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4725174034 ↔ P 42526566305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 220, value 2. -/
theorem cell14_meet : iter 220 4725174034 = iter 220 42526566305 := by
  decide +kernel
/-- Cell 16 at j = 250: u = 27811 + 250*131072 = 32795811, B = 18890387218, arrivals 158/223. -/
theorem cell16_arrivals :
    iter 158 18890387218 = 1 ∧ iter 223 170013484961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18890387218 ↔ P 170013484961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 18890387218 ≠ iter k 170013484961 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 250: u = 224419 + 250*262144 = 65760419, B = 37878001426, arrivals 140/151. -/
theorem cell17_arrivals :
    iter 140 37878001426 = 1 ∧ iter 151 340902012833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37878001426 ↔ P 340902012833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 37878001426 ≠ iter k 340902012833 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 250: u = 93347 + 250*524288 = 131165347, B = 75551239954, arrivals 122/225. -/
theorem cell18_arrivals :
    iter 122 75551239954 = 1 ∧ iter 225 679961159585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75551239954 ↔ P 679961159585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 75551239954 ≠ iter k 679961159585 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 250: u = 409824419 + 250*452984832 = 113656032419, B = 65465874673426, arrivals 230/241. -/
theorem cell28_arrivals :
    iter 230 65465874673426 = 1 ∧ iter 241 589192872060833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65465874673426 ↔ P 589192872060833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 65465874673426 ≠ iter k 589192872060833 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 250: [0, 1, 4, 9, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 288082 ≠ iter k 2592737 ∧
    iter k 576658 ≠ iter k 5189921 ∧
    iter k 4619026 ≠ iter k 41571233 ∧
    iter k 147844882 ≠ iter k 1330603937 ∧
    iter k 18890387218 ≠ iter k 170013484961 ∧
    iter k 37878001426 ≠ iter k 340902012833 ∧
    iter k 75551239954 ≠ iter k 679961159585 ∧
    iter k 65465874673426 ≠ iter k 589192872060833 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ250
