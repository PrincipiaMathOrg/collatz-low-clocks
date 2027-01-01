set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4043.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4043, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4043 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4043.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4043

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










/-- Cell 0 at j = 4043: u = 0 + 4043*2 = 8086, B = 4657618, arrivals 192/173. -/
theorem cell0_arrivals :
    iter 192 4657618 = 1 ∧ iter 173 41918561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4657618 ↔ P 41918561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4657618 ≠ iter k 41918561 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4043: u = 1 + 4043*4 = 16173, B = 9315730, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9315730 = 1 ∧ iter 90 83841569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9315730 ↔ P 83841569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 17507. -/
theorem cell1_meet : iter 36 9315730 = iter 36 83841569 := by
  decide +kernel
/-- Cell 2 at j = 4043: u = 7 + 4043*8 = 32351, B = 18634258, arrivals 110/251. -/
theorem cell2_arrivals :
    iter 110 18634258 = 1 ∧ iter 251 167708321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18634258 ↔ P 167708321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18634258 ≠ iter k 167708321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4043: u = 11 + 4043*16 = 64699, B = 37266706, arrivals 214/214. -/
theorem cell3_arrivals :
    iter 214 37266706 = 1 ∧ iter 214 335400353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37266706 ↔ P 335400353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 695. -/
theorem cell3_meet : iter 133 37266706 = iter 133 335400353 := by
  decide +kernel
/-- Cell 4 at j = 4043: u = 19 + 4043*32 = 129395, B = 74531602, arrivals 112/139. -/
theorem cell4_arrivals :
    iter 112 74531602 = 1 ∧ iter 139 670784417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74531602 ↔ P 670784417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 74531602 ≠ iter k 670784417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4043: u = 3 + 4043*64 = 258755, B = 149042962, arrivals 94/113. -/
theorem cell5_arrivals :
    iter 94 149042962 = 1 ∧ iter 113 1341386657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149042962 ↔ P 1341386657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149042962 ≠ iter k 1341386657 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4043: u = 99 + 4043*128 = 517603, B = 298139410, arrivals 144/133. -/
theorem cell6_arrivals :
    iter 144 298139410 = 1 ∧ iter 133 2683254689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298139410 ↔ P 2683254689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 298139410 ≠ iter k 2683254689 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4043: u = 35 + 4043*256 = 1035043, B = 596184850, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 596184850 = 1 ∧ iter 134 5365663649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596184850 ↔ P 5365663649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 78, value 71948. -/
theorem cell7_meet : iter 78 596184850 = iter 78 5365663649 := by
  decide +kernel
/-- Cell 8 at j = 4043: u = 419 + 4043*512 = 2070435, B = 1192570642, arrivals 116/195. -/
theorem cell8_arrivals :
    iter 116 1192570642 = 1 ∧ iter 195 10733135777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1192570642 ↔ P 10733135777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1192570642 ≠ iter k 10733135777 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4043: u = 675 + 4043*1024 = 4140707, B = 2385047314, arrivals 109/144. -/
theorem cell9_arrivals :
    iter 109 2385047314 = 1 ∧ iter 144 21465425825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2385047314 ↔ P 21465425825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2385047314 ≠ iter k 21465425825 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4043: u = 163 + 4043*2048 = 8280227, B = 4769410834, arrivals 202/118. -/
theorem cell10_arrivals :
    iter 202 4769410834 = 1 ∧ iter 118 42924697505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4769410834 ↔ P 42924697505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 201, value 2. -/
theorem cell10_meet : iter 201 4769410834 = iter 201 42924697505 := by
  decide +kernel
/-- Cell 11 at j = 4043: u = 1187 + 4043*4096 = 16561315, B = 9539317522, arrivals 222/184. -/
theorem cell11_arrivals :
    iter 222 9539317522 = 1 ∧ iter 184 85853857697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9539317522 ↔ P 85853857697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 9539317522 = iter 221 85853857697 := by
  decide +kernel
/-- Cell 12 at j = 4043: u = 7331 + 4043*8192 = 33127587, B = 19081490194, arrivals 120/150. -/
theorem cell12_arrivals :
    iter 120 19081490194 = 1 ∧ iter 150 171733411745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19081490194 ↔ P 171733411745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 149, value 2. -/
theorem cell12_meet : iter 149 19081490194 = iter 149 171733411745 := by
  decide +kernel
/-- Cell 13 at j = 4043: u = 3235 + 4043*16384 = 66243747, B = 38156398354, arrivals 159/121. -/
theorem cell13_arrivals :
    iter 159 38156398354 = 1 ∧ iter 121 343407585185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38156398354 ↔ P 343407585185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 38156398354 = iter 158 343407585185 := by
  decide +kernel
/-- Cell 14 at j = 4043: u = 11427 + 4043*32768 = 132492451, B = 76315651858, arrivals 225/225. -/
theorem cell14_arrivals :
    iter 225 76315651858 = 1 ∧ iter 225 686840866721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76315651858 ↔ P 686840866721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 51, value 9571808. -/
theorem cell14_meet : iter 51 76315651858 = iter 51 686840866721 := by
  decide +kernel
/-- Cell 16 at j = 4043: u = 27811 + 4043*131072 = 529951907, B = 305252298514, arrivals 124/208. -/
theorem cell16_arrivals :
    iter 124 305252298514 = 1 ∧ iter 208 2747270686625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305252298514 ↔ P 2747270686625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 207, value 2. -/
theorem cell16_meet : iter 207 305252298514 = iter 207 2747270686625 := by
  decide +kernel
/-- Cell 17 at j = 4043: u = 224419 + 4043*262144 = 1060072611, B = 610601824018, arrivals 155/155. -/
theorem cell17_arrivals :
    iter 155 610601824018 = 1 ∧ iter 155 5495416416161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610601824018 ↔ P 5495416416161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 92. -/
theorem cell17_meet : iter 142 610601824018 = iter 142 5495416416161 := by
  decide +kernel
/-- Cell 18 at j = 4043: u = 93347 + 4043*524288 = 2119789731, B = 1220998885138, arrivals 126/229. -/
theorem cell18_arrivals :
    iter 126 1220998885138 = 1 ∧ iter 229 10988989966241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220998885138 ↔ P 10988989966241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1220998885138 ≠ iter k 10988989966241 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4043: u = 409824419 + 4043*452984832 = 1831827500195, B = 1055132640112402, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 1055132640112402 = 1 ∧ iter 210 9496193761011617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055132640112402 ↔ P 9496193761011617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 51, value 44112953657. -/
theorem cell28_meet : iter 51 1055132640112402 = iter 51 9496193761011617 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4043: [0, 2, 4, 5, 6, 8, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4657618 ≠ iter k 41918561 ∧
    iter k 18634258 ≠ iter k 167708321 ∧
    iter k 74531602 ≠ iter k 670784417 ∧
    iter k 149042962 ≠ iter k 1341386657 ∧
    iter k 298139410 ≠ iter k 2683254689 ∧
    iter k 1192570642 ≠ iter k 10733135777 ∧
    iter k 2385047314 ≠ iter k 21465425825 ∧
    iter k 1220998885138 ≠ iter k 10988989966241 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4043
