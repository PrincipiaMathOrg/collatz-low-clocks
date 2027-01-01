set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4090.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4090, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4090 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4090.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4090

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










/-- Cell 0 at j = 4090: u = 0 + 4090*2 = 8180, B = 4711762, arrivals 70/211. -/
theorem cell0_arrivals :
    iter 70 4711762 = 1 ∧ iter 211 42405857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4711762 ↔ P 42405857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4711762 ≠ iter k 42405857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4090: u = 1 + 4090*4 = 16361, B = 9424018, arrivals 109/109. -/
theorem cell1_arrivals :
    iter 109 9424018 = 1 ∧ iter 109 84816161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9424018 ↔ P 84816161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 707600. -/
theorem cell1_meet : iter 18 9424018 = iter 18 84816161 := by
  decide +kernel
/-- Cell 2 at j = 4090: u = 7 + 4090*8 = 32727, B = 18850834, arrivals 110/213. -/
theorem cell2_arrivals :
    iter 110 18850834 = 1 ∧ iter 213 169657505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18850834 ↔ P 169657505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18850834 ≠ iter k 169657505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4090: u = 11 + 4090*16 = 65451, B = 37699858, arrivals 92/92. -/
theorem cell3_arrivals :
    iter 92 37699858 = 1 ∧ iter 92 339298721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37699858 ↔ P 339298721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 77, value 38. -/
theorem cell3_meet : iter 77 37699858 = iter 77 339298721 := by
  decide +kernel
/-- Cell 4 at j = 4090: u = 19 + 4090*32 = 130899, B = 75397906, arrivals 112/120. -/
theorem cell4_arrivals :
    iter 112 75397906 = 1 ∧ iter 120 678581153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75397906 ↔ P 678581153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 75397906 = iter 119 678581153 := by
  decide +kernel
/-- Cell 5 at j = 4090: u = 3 + 4090*64 = 261763, B = 150775570, arrivals 170/170. -/
theorem cell5_arrivals :
    iter 170 150775570 = 1 ∧ iter 170 1356980129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150775570 ↔ P 1356980129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 6454910. -/
theorem cell5_meet : iter 41 150775570 = iter 41 1356980129 := by
  decide +kernel
/-- Cell 6 at j = 4090: u = 99 + 4090*128 = 523619, B = 301604626, arrivals 160/95. -/
theorem cell6_arrivals :
    iter 160 301604626 = 1 ∧ iter 95 2714441633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301604626 ↔ P 2714441633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 301604626 ≠ iter k 2714441633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4090: u = 35 + 4090*256 = 1047075, B = 603115282, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 603115282 = 1 ∧ iter 99 5428037537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603115282 ↔ P 5428037537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 3022391. -/
theorem cell7_meet : iter 33 603115282 = iter 33 5428037537 := by
  decide +kernel
/-- Cell 8 at j = 4090: u = 419 + 4090*512 = 2094499, B = 1206431506, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 1206431506 = 1 ∧ iter 162 10857883553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1206431506 ↔ P 10857883553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 458584193. -/
theorem cell8_meet : iter 22 1206431506 = iter 22 10857883553 := by
  decide +kernel
/-- Cell 9 at j = 4090: u = 675 + 4090*1024 = 4188835, B = 2412769042, arrivals 323/147. -/
theorem cell9_arrivals :
    iter 323 2412769042 = 1 ∧ iter 147 21714921377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2412769042 ↔ P 21714921377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 322, value 2. -/
theorem cell9_meet : iter 322 2412769042 = iter 322 21714921377 := by
  decide +kernel
/-- Cell 10 at j = 4090: u = 163 + 4090*2048 = 8376483, B = 4824854290, arrivals 221/148. -/
theorem cell10_arrivals :
    iter 221 4824854290 = 1 ∧ iter 148 43423688609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4824854290 ↔ P 43423688609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4824854290 ≠ iter k 43423688609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4090: u = 1187 + 4090*4096 = 16753827, B = 9650204434, arrivals 130/165. -/
theorem cell11_arrivals :
    iter 130 9650204434 = 1 ∧ iter 165 86851839905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9650204434 ↔ P 86851839905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9650204434 ≠ iter k 86851839905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4090: u = 7331 + 4090*8192 = 33512611, B = 19303264018, arrivals 128/326. -/
theorem cell12_arrivals :
    iter 128 19303264018 = 1 ∧ iter 326 173729376161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19303264018 ↔ P 173729376161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 325, value 2. -/
theorem cell12_meet : iter 325 19303264018 = iter 325 173729376161 := by
  decide +kernel
/-- Cell 13 at j = 4090: u = 3235 + 4090*16384 = 67013795, B = 38599946002, arrivals 205/167. -/
theorem cell13_arrivals :
    iter 205 38599946002 = 1 ∧ iter 167 347399514017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38599946002 ↔ P 347399514017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 38599946002 = iter 204 347399514017 := by
  decide +kernel
/-- Cell 14 at j = 4090: u = 11427 + 4090*32768 = 134032547, B = 77202747154, arrivals 133/168. -/
theorem cell14_arrivals :
    iter 133 77202747154 = 1 ∧ iter 168 694824724385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77202747154 ↔ P 694824724385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77202747154 ≠ iter k 694824724385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4090: u = 27811 + 4090*131072 = 536112291, B = 308800679698, arrivals 162/181. -/
theorem cell16_arrivals :
    iter 162 308800679698 = 1 ∧ iter 181 2779206117281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308800679698 ↔ P 2779206117281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 308800679698 ≠ iter k 2779206117281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4090: u = 224419 + 4090*262144 = 1072393379, B = 617698586386, arrivals 171/228. -/
theorem cell17_arrivals :
    iter 171 617698586386 = 1 ∧ iter 228 5559287277473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617698586386 ↔ P 5559287277473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 617698586386 ≠ iter k 5559287277473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4090: u = 93347 + 4090*524288 = 2144431267, B = 1235192409874, arrivals 191/183. -/
theorem cell18_arrivals :
    iter 191 1235192409874 = 1 ∧ iter 183 11116731688865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1235192409874 ↔ P 11116731688865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 1235192409874 = iter 190 11116731688865 := by
  decide +kernel
/-- Cell 28 at j = 4090: u = 409824419 + 4090*452984832 = 1853117787299, B = 1067395845484306, arrivals 177/253. -/
theorem cell28_arrivals :
    iter 177 1067395845484306 = 1 ∧ iter 253 9606562609358753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067395845484306 ↔ P 9606562609358753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 1067395845484306 = iter 252 9606562609358753 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 4090: [0, 2, 6, 10, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4711762 ≠ iter k 42405857 ∧
    iter k 18850834 ≠ iter k 169657505 ∧
    iter k 301604626 ≠ iter k 2714441633 ∧
    iter k 4824854290 ≠ iter k 43423688609 ∧
    iter k 9650204434 ≠ iter k 86851839905 ∧
    iter k 77202747154 ≠ iter k 694824724385 ∧
    iter k 308800679698 ≠ iter k 2779206117281 ∧
    iter k 617698586386 ≠ iter k 5559287277473 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4090
