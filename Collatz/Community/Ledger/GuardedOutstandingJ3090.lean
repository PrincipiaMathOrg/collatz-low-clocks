set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3090.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3090, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3090 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3090.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3090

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










/-- Cell 0 at j = 3090: u = 0 + 3090*2 = 6180, B = 3559762, arrivals 171/68. -/
theorem cell0_arrivals :
    iter 171 3559762 = 1 ∧ iter 68 32037857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3559762 ↔ P 32037857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3559762 ≠ iter k 32037857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3090: u = 1 + 3090*4 = 12361, B = 7120018, arrivals 72/172. -/
theorem cell1_arrivals :
    iter 72 7120018 = 1 ∧ iter 172 64080161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7120018 ↔ P 64080161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7120018 = iter 171 64080161 := by
  decide +kernel
/-- Cell 2 at j = 3090: u = 7 + 3090*8 = 24727, B = 14242834, arrivals 84/116. -/
theorem cell2_arrivals :
    iter 84 14242834 = 1 ∧ iter 116 128185505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14242834 ↔ P 128185505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14242834 = iter 115 128185505 := by
  decide +kernel
/-- Cell 3 at j = 3090: u = 11 + 3090*16 = 49451, B = 28483858, arrivals 136/139. -/
theorem cell3_arrivals :
    iter 136 28483858 = 1 ∧ iter 139 256354721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28483858 ↔ P 256354721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28483858 ≠ iter k 256354721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3090: u = 19 + 3090*32 = 98899, B = 56965906, arrivals 86/75. -/
theorem cell4_arrivals :
    iter 86 56965906 = 1 ∧ iter 75 512693153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56965906 ↔ P 512693153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56965906 ≠ iter k 512693153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3090: u = 3 + 3090*64 = 197763, B = 113911570, arrivals 176/103. -/
theorem cell5_arrivals :
    iter 176 113911570 = 1 ∧ iter 103 1025204129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113911570 ↔ P 1025204129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 113911570 ≠ iter k 1025204129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3090: u = 99 + 3090*128 = 395619, B = 227876626, arrivals 139/142. -/
theorem cell6_arrivals :
    iter 139 227876626 = 1 ∧ iter 142 2050889633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227876626 ↔ P 2050889633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 227876626 ≠ iter k 2050889633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3090: u = 35 + 3090*256 = 791075, B = 455659282, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 455659282 = 1 ∧ iter 178 4100933537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455659282 ↔ P 4100933537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 59, value 162749. -/
theorem cell7_meet : iter 59 455659282 = iter 59 4100933537 := by
  decide +kernel
/-- Cell 8 at j = 3090: u = 419 + 3090*512 = 1582499, B = 911519506, arrivals 366/366. -/
theorem cell8_arrivals :
    iter 366 911519506 = 1 ∧ iter 366 8203675553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911519506 ↔ P 8203675553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 153992603. -/
theorem cell8_meet : iter 20 911519506 = iter 20 8203675553 := by
  decide +kernel
/-- Cell 9 at j = 3090: u = 675 + 3090*1024 = 3164835, B = 1822945042, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1822945042 = 1 ∧ iter 180 16406505377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1822945042 ↔ P 16406505377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 63, value 13565. -/
theorem cell9_meet : iter 63 1822945042 = iter 63 16406505377 := by
  decide +kernel
/-- Cell 10 at j = 3090: u = 163 + 3090*2048 = 6328483, B = 3645206290, arrivals 162/181. -/
theorem cell10_arrivals :
    iter 162 3645206290 = 1 ∧ iter 181 32806856609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3645206290 ↔ P 32806856609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3645206290 ≠ iter k 32806856609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3090: u = 1187 + 3090*4096 = 12657827, B = 7290908434, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 7290908434 = 1 ∧ iter 144 65618175905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7290908434 ↔ P 65618175905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 74, value 57935. -/
theorem cell11_meet : iter 74 7290908434 = iter 74 65618175905 := by
  decide +kernel
/-- Cell 12 at j = 3090: u = 7331 + 3090*8192 = 25320611, B = 14584672018, arrivals 148/191. -/
theorem cell12_arrivals :
    iter 148 14584672018 = 1 ∧ iter 191 131262048161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14584672018 ↔ P 131262048161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14584672018 ≠ iter k 131262048161 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3090: u = 3235 + 3090*16384 = 50629795, B = 29162762002, arrivals 111/222. -/
theorem cell13_arrivals :
    iter 111 29162762002 = 1 ∧ iter 222 262464858017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29162762002 ↔ P 262464858017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29162762002 ≠ iter k 262464858017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3090: u = 11427 + 3090*32768 = 101264547, B = 58328379154, arrivals 128/212. -/
theorem cell14_arrivals :
    iter 128 58328379154 = 1 ∧ iter 212 524955412385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58328379154 ↔ P 524955412385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 58328379154 = iter 211 524955412385 := by
  decide +kernel
/-- Cell 16 at j = 3090: u = 27811 + 3090*131072 = 405040291, B = 233303207698, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 233303207698 = 1 ∧ iter 214 2099728869281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233303207698 ↔ P 2099728869281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 389717291. -/
theorem cell16_meet : iter 33 233303207698 = iter 33 2099728869281 := by
  decide +kernel
/-- Cell 17 at j = 3090: u = 224419 + 3090*262144 = 810249379, B = 466703642386, arrivals 188/215. -/
theorem cell17_arrivals :
    iter 188 466703642386 = 1 ∧ iter 215 4200332781473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466703642386 ↔ P 4200332781473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 466703642386 ≠ iter k 4200332781473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3090: u = 93347 + 3090*524288 = 1620143267, B = 933202521874, arrivals 227/227. -/
theorem cell18_arrivals :
    iter 227 933202521874 = 1 ∧ iter 227 8398822696865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933202521874 ↔ P 8398822696865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 41, value 164410166. -/
theorem cell18_meet : iter 41 933202521874 = iter 41 8398822696865 := by
  decide +kernel
/-- Cell 28 at j = 3090: u = 409824419 + 3090*452984832 = 1400132955299, B = 806476582252306, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 806476582252306 = 1 ∧ iter 175 7258289240270753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806476582252306 ↔ P 7258289240270753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 142083787007. -/
theorem cell28_meet : iter 41 806476582252306 = iter 41 7258289240270753 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3090: [0, 3, 4, 5, 6, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3559762 ≠ iter k 32037857 ∧
    iter k 28483858 ≠ iter k 256354721 ∧
    iter k 56965906 ≠ iter k 512693153 ∧
    iter k 113911570 ≠ iter k 1025204129 ∧
    iter k 227876626 ≠ iter k 2050889633 ∧
    iter k 3645206290 ≠ iter k 32806856609 ∧
    iter k 14584672018 ≠ iter k 131262048161 ∧
    iter k 29162762002 ≠ iter k 262464858017 ∧
    iter k 466703642386 ≠ iter k 4200332781473 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3090
