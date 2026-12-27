set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 882.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 882, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 882 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 882.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ882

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










/-- Cell 0 at j = 882: u = 0 + 882*2 = 1764, B = 1016146, arrivals 58/147. -/
theorem cell0_arrivals :
    iter 58 1016146 = 1 ∧ iter 147 9145313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1016146 ↔ P 9145313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1016146 ≠ iter k 9145313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 882: u = 1 + 882*4 = 3529, B = 2032786, arrivals 75/59. -/
theorem cell1_arrivals :
    iter 75 2032786 = 1 ∧ iter 59 18295073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2032786 ↔ P 18295073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 74, value 2. -/
theorem cell1_meet : iter 74 2032786 = iter 74 18295073 := by
  decide +kernel
/-- Cell 2 at j = 882: u = 7 + 882*8 = 7063, B = 4068370, arrivals 149/168. -/
theorem cell2_arrivals :
    iter 149 4068370 = 1 ∧ iter 168 36615329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4068370 ↔ P 36615329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4068370 ≠ iter k 36615329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 882: u = 11 + 882*16 = 14123, B = 8134930, arrivals 188/169. -/
theorem cell3_arrivals :
    iter 188 8134930 = 1 ∧ iter 169 73214369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8134930 ↔ P 73214369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8134930 ≠ iter k 73214369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 882: u = 19 + 882*32 = 28243, B = 16268050, arrivals 94/162. -/
theorem cell4_arrivals :
    iter 94 16268050 = 1 ∧ iter 162 146412449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16268050 ↔ P 146412449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 16268050 = iter 161 146412449 := by
  decide +kernel
/-- Cell 5 at j = 882: u = 3 + 882*64 = 56451, B = 32515858, arrivals 179/217. -/
theorem cell5_arrivals :
    iter 179 32515858 = 1 ∧ iter 217 292642721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32515858 ↔ P 292642721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 216, value 2. -/
theorem cell5_meet : iter 216 32515858 = iter 216 292642721 := by
  decide +kernel
/-- Cell 6 at j = 882: u = 99 + 882*128 = 112995, B = 65085202, arrivals 64/172. -/
theorem cell6_arrivals :
    iter 64 65085202 = 1 ∧ iter 172 585766817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65085202 ↔ P 585766817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 65085202 = iter 171 585766817 := by
  decide +kernel
/-- Cell 7 at j = 882: u = 35 + 882*256 = 225827, B = 130076434, arrivals 257/65. -/
theorem cell7_arrivals :
    iter 257 130076434 = 1 ∧ iter 65 1170687905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130076434 ↔ P 1170687905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 256, value 2. -/
theorem cell7_meet : iter 256 130076434 = iter 256 1170687905 := by
  decide +kernel
/-- Cell 8 at j = 882: u = 419 + 882*512 = 452003, B = 260353810, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 260353810 = 1 ∧ iter 98 2343184289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260353810 ↔ P 2343184289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 43984316. -/
theorem cell8_meet : iter 20 260353810 = iter 20 2343184289 := by
  decide +kernel
/-- Cell 9 at j = 882: u = 675 + 882*1024 = 903843, B = 520613650, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 520613650 = 1 ∧ iter 167 4685522849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 520613650 ↔ P 4685522849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 1857350. -/
theorem cell9_meet : iter 43 520613650 = iter 43 4685522849 := by
  decide +kernel
/-- Cell 10 at j = 882: u = 163 + 882*2048 = 1806499, B = 1040543506, arrivals 157/195. -/
theorem cell10_arrivals :
    iter 157 1040543506 = 1 ∧ iter 195 9364891553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040543506 ↔ P 9364891553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 1040543506 = iter 194 9364891553 := by
  decide +kernel
/-- Cell 11 at j = 882: u = 1187 + 882*4096 = 3613859, B = 2081582866, arrivals 101/196. -/
theorem cell11_arrivals :
    iter 101 2081582866 = 1 ∧ iter 196 18734245793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2081582866 ↔ P 18734245793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2081582866 ≠ iter k 18734245793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 882: u = 7331 + 882*8192 = 7232675, B = 4166020882, arrivals 102/178. -/
theorem cell12_arrivals :
    iter 102 4166020882 = 1 ∧ iter 178 37494187937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4166020882 ↔ P 37494187937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 4166020882 = iter 177 37494187937 := by
  decide +kernel
/-- Cell 13 at j = 882: u = 3235 + 882*16384 = 14453923, B = 8325459730, arrivals 206/168. -/
theorem cell13_arrivals :
    iter 206 8325459730 = 1 ∧ iter 168 74929137569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8325459730 ↔ P 74929137569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 8325459730 = iter 205 74929137569 := by
  decide +kernel
/-- Cell 14 at j = 882: u = 11427 + 882*32768 = 28912803, B = 16653774610, arrivals 104/291. -/
theorem cell14_arrivals :
    iter 104 16653774610 = 1 ∧ iter 291 149883971489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16653774610 ↔ P 149883971489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16653774610 ≠ iter k 149883971489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 882: u = 27811 + 882*131072 = 115633315, B = 66604789522, arrivals 106/201. -/
theorem cell16_arrivals :
    iter 106 66604789522 = 1 ∧ iter 201 599443105697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66604789522 ↔ P 599443105697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 66604789522 ≠ iter k 599443105697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 882: u = 224419 + 882*262144 = 231435427, B = 133306806034, arrivals 183/248. -/
theorem cell17_arrivals :
    iter 183 133306806034 = 1 ∧ iter 248 1199761254305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133306806034 ↔ P 1199761254305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 133306806034 ≠ iter k 1199761254305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 882: u = 93347 + 882*524288 = 462515363, B = 266408849170, arrivals 184/108. -/
theorem cell18_arrivals :
    iter 184 266408849170 = 1 ∧ iter 108 2397679642529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266408849170 ↔ P 2397679642529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 266408849170 = iter 183 2397679642529 := by
  decide +kernel
/-- Cell 28 at j = 882: u = 409824419 + 882*452984832 = 399942446243, B = 230366849036050, arrivals 311/151. -/
theorem cell28_arrivals :
    iter 311 230366849036050 = 1 ∧ iter 151 2073301641324449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230366849036050 ↔ P 2073301641324449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 310, value 2. -/
theorem cell28_meet : iter 310 230366849036050 = iter 310 2073301641324449 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 882: [0, 2, 3, 11, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1016146 ≠ iter k 9145313 ∧
    iter k 4068370 ≠ iter k 36615329 ∧
    iter k 8134930 ≠ iter k 73214369 ∧
    iter k 2081582866 ≠ iter k 18734245793 ∧
    iter k 16653774610 ≠ iter k 149883971489 ∧
    iter k 66604789522 ≠ iter k 599443105697 ∧
    iter k 133306806034 ≠ iter k 1199761254305 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ882
