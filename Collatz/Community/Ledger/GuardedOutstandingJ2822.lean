set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2822.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2822, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2822 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2822.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2822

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










/-- Cell 0 at j = 2822: u = 0 + 2822*2 = 5644, B = 3251026, arrivals 79/174. -/
theorem cell0_arrivals :
    iter 79 3251026 = 1 ∧ iter 174 29259233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3251026 ↔ P 29259233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3251026 ≠ iter k 29259233 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2822: u = 1 + 2822*4 = 11289, B = 6502546, arrivals 175/99. -/
theorem cell1_arrivals :
    iter 175 6502546 = 1 ∧ iter 99 58522913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6502546 ↔ P 58522913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 174, value 2. -/
theorem cell1_meet : iter 174 6502546 = iter 174 58522913 := by
  decide +kernel
/-- Cell 2 at j = 2822: u = 7 + 2822*8 = 22583, B = 13007890, arrivals 100/176. -/
theorem cell2_arrivals :
    iter 100 13007890 = 1 ∧ iter 176 117071009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13007890 ↔ P 117071009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 13007890 = iter 175 117071009 := by
  decide +kernel
/-- Cell 3 at j = 2822: u = 11 + 2822*16 = 45163, B = 26013970, arrivals 120/139. -/
theorem cell3_arrivals :
    iter 120 26013970 = 1 ∧ iter 139 234125729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26013970 ↔ P 234125729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26013970 ≠ iter k 234125729 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2822: u = 19 + 2822*32 = 90323, B = 52026130, arrivals 224/167. -/
theorem cell4_arrivals :
    iter 224 52026130 = 1 ∧ iter 167 468235169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52026130 ↔ P 468235169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52026130 ≠ iter k 468235169 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2822: u = 3 + 2822*64 = 180611, B = 104032018, arrivals 103/136. -/
theorem cell5_arrivals :
    iter 103 104032018 = 1 ∧ iter 136 936288161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104032018 ↔ P 936288161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 104032018 ≠ iter k 936288161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2822: u = 99 + 2822*128 = 361315, B = 208117522, arrivals 104/169. -/
theorem cell6_arrivals :
    iter 104 208117522 = 1 ∧ iter 169 1873057697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208117522 ↔ P 1873057697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 208117522 ≠ iter k 1873057697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2822: u = 35 + 2822*256 = 722467, B = 416141074, arrivals 154/124. -/
theorem cell7_arrivals :
    iter 154 416141074 = 1 ∧ iter 124 3745269665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416141074 ↔ P 3745269665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 416141074 = iter 153 3745269665 := by
  decide +kernel
/-- Cell 8 at j = 2822: u = 419 + 2822*512 = 1445283, B = 832483090, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 832483090 = 1 ∧ iter 171 7492347809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832483090 ↔ P 7492347809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 9888761. -/
theorem cell8_meet : iter 27 832483090 = iter 27 7492347809 := by
  decide +kernel
/-- Cell 9 at j = 2822: u = 675 + 2822*1024 = 2890403, B = 1664872210, arrivals 126/313. -/
theorem cell9_arrivals :
    iter 126 1664872210 = 1 ∧ iter 313 14983849889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1664872210 ↔ P 14983849889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1664872210 ≠ iter k 14983849889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2822: u = 163 + 2822*2048 = 5779619, B = 3329060626, arrivals 157/157. -/
theorem cell10_arrivals :
    iter 157 3329060626 = 1 ∧ iter 157 29961545633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3329060626 ↔ P 29961545633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 59519. -/
theorem cell10_meet : iter 76 3329060626 = iter 76 29961545633 := by
  decide +kernel
/-- Cell 11 at j = 2822: u = 1187 + 2822*4096 = 11560099, B = 6658617106, arrivals 128/142. -/
theorem cell11_arrivals :
    iter 128 6658617106 = 1 ∧ iter 142 59927553953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6658617106 ↔ P 59927553953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 141, value 2. -/
theorem cell11_meet : iter 141 6658617106 = iter 141 59927553953 := by
  decide +kernel
/-- Cell 12 at j = 2822: u = 7331 + 2822*8192 = 23125155, B = 13320089362, arrivals 167/251. -/
theorem cell12_arrivals :
    iter 167 13320089362 = 1 ∧ iter 251 119880804257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13320089362 ↔ P 119880804257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 250, value 2. -/
theorem cell12_meet : iter 250 13320089362 = iter 250 119880804257 := by
  decide +kernel
/-- Cell 13 at j = 2822: u = 3235 + 2822*16384 = 46238883, B = 26633596690, arrivals 157/317. -/
theorem cell13_arrivals :
    iter 157 26633596690 = 1 ∧ iter 317 239702370209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26633596690 ↔ P 239702370209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 316, value 2. -/
theorem cell13_meet : iter 316 26633596690 = iter 316 239702370209 := by
  decide +kernel
/-- Cell 14 at j = 2822: u = 11427 + 2822*32768 = 92482723, B = 53270048530, arrivals 115/253. -/
theorem cell14_arrivals :
    iter 115 53270048530 = 1 ∧ iter 253 479430436769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53270048530 ↔ P 479430436769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 252, value 2. -/
theorem cell14_meet : iter 252 53270048530 = iter 252 479430436769 := by
  decide +kernel
/-- Cell 16 at j = 2822: u = 27811 + 2822*131072 = 369912995, B = 213069885202, arrivals 301/160. -/
theorem cell16_arrivals :
    iter 301 213069885202 = 1 ∧ iter 160 1917628966817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213069885202 ↔ P 1917628966817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 213069885202 ≠ iter k 1917628966817 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2822: u = 224419 + 2822*262144 = 739994787, B = 426236997394, arrivals 237/210. -/
theorem cell17_arrivals :
    iter 237 426236997394 = 1 ∧ iter 210 3836132976545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426236997394 ↔ P 3836132976545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 426236997394 ≠ iter k 3836132976545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2822: u = 93347 + 2822*524288 = 1479634083, B = 852269231890, arrivals 154/219. -/
theorem cell18_arrivals :
    iter 154 852269231890 = 1 ∧ iter 219 7670423087009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852269231890 ↔ P 7670423087009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 852269231890 ≠ iter k 7670423087009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2822: u = 409824419 + 2822*452984832 = 1278733020323, B = 736550219706130, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 736550219706130 = 1 ∧ iter 251 6628951977355169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736550219706130 ↔ P 6628951977355169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 135, value 380963432. -/
theorem cell28_meet : iter 135 736550219706130 = iter 135 6628951977355169 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2822: [0, 3, 4, 5, 6, 9, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3251026 ≠ iter k 29259233 ∧
    iter k 26013970 ≠ iter k 234125729 ∧
    iter k 52026130 ≠ iter k 468235169 ∧
    iter k 104032018 ≠ iter k 936288161 ∧
    iter k 208117522 ≠ iter k 1873057697 ∧
    iter k 1664872210 ≠ iter k 14983849889 ∧
    iter k 213069885202 ≠ iter k 1917628966817 ∧
    iter k 426236997394 ≠ iter k 3836132976545 ∧
    iter k 852269231890 ≠ iter k 7670423087009 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2822
