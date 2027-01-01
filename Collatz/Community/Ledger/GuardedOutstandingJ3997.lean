set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3997.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3997, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3997 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3997.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3997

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










/-- Cell 0 at j = 3997: u = 0 + 3997*2 = 7994, B = 4604626, arrivals 146/108. -/
theorem cell0_arrivals :
    iter 146 4604626 = 1 ∧ iter 108 41441633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4604626 ↔ P 41441633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 145, value 2. -/
theorem cell0_meet : iter 145 4604626 = iter 145 41441633 := by
  decide +kernel
/-- Cell 1 at j = 3997: u = 1 + 3997*4 = 15989, B = 9209746, arrivals 101/74. -/
theorem cell1_arrivals :
    iter 101 9209746 = 1 ∧ iter 74 82887713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9209746 ↔ P 82887713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9209746 ≠ iter k 82887713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3997: u = 7 + 3997*8 = 31983, B = 18422290, arrivals 194/75. -/
theorem cell2_arrivals :
    iter 194 18422290 = 1 ∧ iter 75 165800609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18422290 ↔ P 165800609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18422290 ≠ iter k 165800609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3997: u = 11 + 3997*16 = 63963, B = 36842770, arrivals 76/214. -/
theorem cell3_arrivals :
    iter 76 36842770 = 1 ∧ iter 214 331584929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36842770 ↔ P 331584929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 36842770 = iter 213 331584929 := by
  decide +kernel
/-- Cell 4 at j = 3997: u = 19 + 3997*32 = 127923, B = 73683730, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 73683730 = 1 ∧ iter 142 663153569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73683730 ↔ P 663153569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 68, value 337241. -/
theorem cell4_meet : iter 68 73683730 = iter 68 663153569 := by
  decide +kernel
/-- Cell 5 at j = 3997: u = 3 + 3997*64 = 255811, B = 147347218, arrivals 143/151. -/
theorem cell5_arrivals :
    iter 143 147347218 = 1 ∧ iter 151 1326124961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147347218 ↔ P 1326124961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 147347218 = iter 150 1326124961 := by
  decide +kernel
/-- Cell 6 at j = 3997: u = 99 + 3997*128 = 511715, B = 294747922, arrivals 198/152. -/
theorem cell6_arrivals :
    iter 198 294747922 = 1 ∧ iter 152 2652731297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294747922 ↔ P 2652731297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 294747922 = iter 197 2652731297 := by
  decide +kernel
/-- Cell 7 at j = 3997: u = 35 + 3997*256 = 1023267, B = 589401874, arrivals 129/80. -/
theorem cell7_arrivals :
    iter 129 589401874 = 1 ∧ iter 80 5304616865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589401874 ↔ P 5304616865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 589401874 ≠ iter k 5304616865 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3997: u = 419 + 3997*512 = 2046883, B = 1179004690, arrivals 81/162. -/
theorem cell8_arrivals :
    iter 81 1179004690 = 1 ∧ iter 162 10611042209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1179004690 ↔ P 10611042209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1179004690 ≠ iter k 10611042209 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3997: u = 675 + 3997*1024 = 4093603, B = 2357915410, arrivals 155/147. -/
theorem cell9_arrivals :
    iter 155 2357915410 = 1 ∧ iter 147 21221238689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2357915410 ↔ P 21221238689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2357915410 = iter 154 21221238689 := by
  decide +kernel
/-- Cell 10 at j = 3997: u = 163 + 3997*2048 = 8186019, B = 4715147026, arrivals 132/137. -/
theorem cell10_arrivals :
    iter 132 4715147026 = 1 ∧ iter 137 42436323233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4715147026 ↔ P 42436323233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4715147026 ≠ iter k 42436323233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3997: u = 1187 + 3997*4096 = 16372899, B = 9430789906, arrivals 149/119. -/
theorem cell11_arrivals :
    iter 149 9430789906 = 1 ∧ iter 119 84877109153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9430789906 ↔ P 84877109153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 9430789906 = iter 148 84877109153 := by
  decide +kernel
/-- Cell 12 at j = 3997: u = 7331 + 3997*8192 = 32750755, B = 18864434962, arrivals 166/134. -/
theorem cell12_arrivals :
    iter 166 18864434962 = 1 ∧ iter 134 169779914657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18864434962 ↔ P 169779914657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 18864434962 = iter 165 169779914657 := by
  decide +kernel
/-- Cell 13 at j = 3997: u = 3235 + 3997*16384 = 65490083, B = 37722287890, arrivals 159/205. -/
theorem cell13_arrivals :
    iter 159 37722287890 = 1 ∧ iter 205 339500591009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37722287890 ↔ P 339500591009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 37722287890 = iter 204 339500591009 := by
  decide +kernel
/-- Cell 14 at j = 3997: u = 11427 + 3997*32768 = 130985123, B = 75447430930, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 75447430930 = 1 ∧ iter 152 679026878369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75447430930 ↔ P 679026878369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 119, value 14438. -/
theorem cell14_meet : iter 119 75447430930 = iter 119 679026878369 := by
  decide +kernel
/-- Cell 16 at j = 3997: u = 27811 + 3997*131072 = 523922595, B = 301779414802, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 301779414802 = 1 ∧ iter 154 2716014733217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301779414802 ↔ P 2716014733217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 133, value 857. -/
theorem cell16_meet : iter 133 301779414802 = iter 133 2716014733217 := by
  decide +kernel
/-- Cell 17 at j = 3997: u = 224419 + 3997*262144 = 1048013987, B = 603656056594, arrivals 163/163. -/
theorem cell17_arrivals :
    iter 163 603656056594 = 1 ∧ iter 163 5432904509345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603656056594 ↔ P 5432904509345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 157, value 20. -/
theorem cell17_meet : iter 157 603656056594 = iter 157 5432904509345 := by
  decide +kernel
/-- Cell 18 at j = 3997: u = 93347 + 3997*524288 = 2095672483, B = 1207107350290, arrivals 156/172. -/
theorem cell18_arrivals :
    iter 156 1207107350290 = 1 ∧ iter 172 10863966152609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1207107350290 ↔ P 10863966152609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 1207107350290 = iter 171 10863966152609 := by
  decide +kernel
/-- Cell 28 at j = 3997: u = 409824419 + 3997*452984832 = 1810990197923, B = 1043130354003730, arrivals 207/234. -/
theorem cell28_arrivals :
    iter 207 1043130354003730 = 1 ∧ iter 234 9388173186033569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1043130354003730 ↔ P 9388173186033569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1043130354003730 ≠ iter k 9388173186033569 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3997: [1, 2, 7, 8, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9209746 ≠ iter k 82887713 ∧
    iter k 18422290 ≠ iter k 165800609 ∧
    iter k 589401874 ≠ iter k 5304616865 ∧
    iter k 1179004690 ≠ iter k 10611042209 ∧
    iter k 4715147026 ≠ iter k 42436323233 ∧
    iter k 1043130354003730 ≠ iter k 9388173186033569 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3997
