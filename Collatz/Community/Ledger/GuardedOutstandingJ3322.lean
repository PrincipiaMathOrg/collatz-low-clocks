set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3322.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3322, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3322 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3322.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3322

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










/-- Cell 0 at j = 3322: u = 0 + 3322*2 = 6644, B = 3827026, arrivals 206/152. -/
theorem cell0_arrivals :
    iter 206 3827026 = 1 ∧ iter 152 34443233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3827026 ↔ P 34443233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 205, value 2. -/
theorem cell0_meet : iter 205 3827026 = iter 205 34443233 := by
  decide +kernel
/-- Cell 1 at j = 3322: u = 1 + 3322*4 = 13289, B = 7654546, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 7654546 = 1 ∧ iter 161 68890913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7654546 ↔ P 68890913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 2909621. -/
theorem cell1_meet : iter 22 7654546 = iter 22 68890913 := by
  decide +kernel
/-- Cell 2 at j = 3322: u = 7 + 3322*8 = 26583, B = 15311890, arrivals 78/246. -/
theorem cell2_arrivals :
    iter 78 15311890 = 1 ∧ iter 246 137807009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15311890 ↔ P 137807009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 245, value 2. -/
theorem cell2_meet : iter 245 15311890 = iter 245 137807009 := by
  decide +kernel
/-- Cell 3 at j = 3322: u = 11 + 3322*16 = 53163, B = 30621970, arrivals 87/117. -/
theorem cell3_arrivals :
    iter 87 30621970 = 1 ∧ iter 117 275597729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30621970 ↔ P 275597729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 30621970 = iter 116 275597729 := by
  decide +kernel
/-- Cell 4 at j = 3322: u = 19 + 3322*32 = 106323, B = 61242130, arrivals 88/91. -/
theorem cell4_arrivals :
    iter 88 61242130 = 1 ∧ iter 91 551179169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61242130 ↔ P 551179169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61242130 ≠ iter k 551179169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3322: u = 3 + 3322*64 = 212611, B = 122464018, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 122464018 = 1 ∧ iter 157 1102176161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122464018 ↔ P 1102176161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 41, value 5242853. -/
theorem cell5_meet : iter 41 122464018 = iter 41 1102176161 := by
  decide +kernel
/-- Cell 6 at j = 3322: u = 99 + 3322*128 = 425315, B = 244981522, arrivals 204/82. -/
theorem cell6_arrivals :
    iter 204 244981522 = 1 ∧ iter 82 2204833697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244981522 ↔ P 2204833697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 244981522 = iter 203 2204833697 := by
  decide +kernel
/-- Cell 7 at j = 3322: u = 35 + 3322*256 = 850467, B = 489869074, arrivals 205/167. -/
theorem cell7_arrivals :
    iter 205 489869074 = 1 ∧ iter 167 4408821665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489869074 ↔ P 4408821665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 204, value 2. -/
theorem cell7_meet : iter 204 489869074 = iter 204 4408821665 := by
  decide +kernel
/-- Cell 8 at j = 3322: u = 419 + 3322*512 = 1701283, B = 979939090, arrivals 401/401. -/
theorem cell8_arrivals :
    iter 401 979939090 = 1 ∧ iter 401 8819451809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979939090 ↔ P 8819451809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 372490751. -/
theorem cell8_meet : iter 22 979939090 = iter 22 8819451809 := by
  decide +kernel
/-- Cell 9 at j = 3322: u = 675 + 3322*1024 = 3402403, B = 1959784210, arrivals 169/150. -/
theorem cell9_arrivals :
    iter 169 1959784210 = 1 ∧ iter 150 17638057889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1959784210 ↔ P 17638057889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1959784210 ≠ iter k 17638057889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3322: u = 163 + 3322*2048 = 6803619, B = 3918884626, arrivals 143/97. -/
theorem cell10_arrivals :
    iter 143 3918884626 = 1 ∧ iter 97 35269961633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3918884626 ↔ P 35269961633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3918884626 = iter 142 35269961633 := by
  decide +kernel
/-- Cell 11 at j = 3322: u = 1187 + 3322*4096 = 13608099, B = 7838265106, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 7838265106 = 1 ∧ iter 179 70544385953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7838265106 ↔ P 70544385953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 157119527. -/
theorem cell11_meet : iter 31 7838265106 = iter 31 70544385953 := by
  decide +kernel
/-- Cell 12 at j = 3322: u = 7331 + 3322*8192 = 27221155, B = 15679385362, arrivals 148/210. -/
theorem cell12_arrivals :
    iter 148 15679385362 = 1 ∧ iter 210 141114468257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15679385362 ↔ P 141114468257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 209, value 2. -/
theorem cell12_meet : iter 209 15679385362 = iter 209 141114468257 := by
  decide +kernel
/-- Cell 13 at j = 3322: u = 3235 + 3322*16384 = 54430883, B = 31352188690, arrivals 219/233. -/
theorem cell13_arrivals :
    iter 219 31352188690 = 1 ∧ iter 233 282169698209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31352188690 ↔ P 282169698209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 232, value 2. -/
theorem cell13_meet : iter 232 31352188690 = iter 232 282169698209 := by
  decide +kernel
/-- Cell 14 at j = 3322: u = 11427 + 3322*32768 = 108866723, B = 62707232530, arrivals 239/220. -/
theorem cell14_arrivals :
    iter 239 62707232530 = 1 ∧ iter 220 564365092769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62707232530 ↔ P 564365092769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62707232530 ≠ iter k 564365092769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3322: u = 27811 + 3322*131072 = 435448995, B = 250818621202, arrivals 222/184. -/
theorem cell16_arrivals :
    iter 222 250818621202 = 1 ∧ iter 184 2257367590817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250818621202 ↔ P 2257367590817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 250818621202 = iter 221 2257367590817 := by
  decide +kernel
/-- Cell 17 at j = 3322: u = 224419 + 3322*262144 = 871066787, B = 501734469394, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 501734469394 = 1 ∧ iter 215 4515610224545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501734469394 ↔ P 4515610224545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 122, value 1334. -/
theorem cell17_meet : iter 122 501734469394 = iter 122 4515610224545 := by
  decide +kernel
/-- Cell 18 at j = 3322: u = 93347 + 3322*524288 = 1741778083, B = 1003264175890, arrivals 140/224. -/
theorem cell18_arrivals :
    iter 140 1003264175890 = 1 ∧ iter 224 9029377583009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003264175890 ↔ P 9029377583009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1003264175890 = iter 223 9029377583009 := by
  decide +kernel
/-- Cell 28 at j = 3322: u = 409824419 + 3322*452984832 = 1505225436323, B = 867009851322130, arrivals 221/267. -/
theorem cell28_arrivals :
    iter 221 867009851322130 = 1 ∧ iter 267 7803088661899169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867009851322130 ↔ P 7803088661899169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 867009851322130 = iter 266 7803088661899169 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3322: [4, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 61242130 ≠ iter k 551179169 ∧
    iter k 1959784210 ≠ iter k 17638057889 ∧
    iter k 62707232530 ≠ iter k 564365092769 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3322
