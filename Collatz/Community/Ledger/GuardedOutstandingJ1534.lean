set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1534.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1534, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1534 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1534.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1534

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










/-- Cell 0 at j = 1534: u = 0 + 1534*2 = 3068, B = 1767250, arrivals 113/86. -/
theorem cell0_arrivals :
    iter 113 1767250 = 1 ∧ iter 86 15905249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1767250 ↔ P 15905249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1767250 ≠ iter k 15905249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1534: u = 1 + 1534*4 = 6137, B = 3534994, arrivals 114/106. -/
theorem cell1_arrivals :
    iter 114 3534994 = 1 ∧ iter 106 31814945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3534994 ↔ P 31814945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3534994 = iter 113 31814945 := by
  decide +kernel
/-- Cell 2 at j = 1534: u = 7 + 1534*8 = 12279, B = 7072786, arrivals 99/275. -/
theorem cell2_arrivals :
    iter 99 7072786 = 1 ∧ iter 275 63655073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7072786 ↔ P 63655073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 274, value 2. -/
theorem cell2_meet : iter 274 7072786 = iter 274 63655073 := by
  decide +kernel
/-- Cell 3 at j = 1534: u = 11 + 1534*16 = 24555, B = 14143762, arrivals 127/295. -/
theorem cell3_arrivals :
    iter 127 14143762 = 1 ∧ iter 295 127293857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14143762 ↔ P 127293857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 294, value 2. -/
theorem cell3_meet : iter 294 14143762 = iter 294 127293857 := by
  decide +kernel
/-- Cell 4 at j = 1534: u = 19 + 1534*32 = 49107, B = 28285714, arrivals 55/55. -/
theorem cell4_arrivals :
    iter 55 28285714 = 1 ∧ iter 55 254571425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28285714 ↔ P 254571425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 199109. -/
theorem cell4_meet : iter 23 28285714 = iter 23 254571425 := by
  decide +kernel
/-- Cell 5 at j = 1534: u = 3 + 1534*64 = 98179, B = 56551186, arrivals 94/91. -/
theorem cell5_arrivals :
    iter 94 56551186 = 1 ∧ iter 91 508960673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56551186 ↔ P 508960673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 56551186 ≠ iter k 508960673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1534: u = 99 + 1534*128 = 196451, B = 113155858, arrivals 119/195. -/
theorem cell6_arrivals :
    iter 119 113155858 = 1 ∧ iter 195 1018402721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113155858 ↔ P 1018402721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 194, value 2. -/
theorem cell6_meet : iter 194 113155858 = iter 194 1018402721 := by
  decide +kernel
/-- Cell 7 at j = 1534: u = 35 + 1534*256 = 392739, B = 226217746, arrivals 96/112. -/
theorem cell7_arrivals :
    iter 96 226217746 = 1 ∧ iter 112 2035959713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226217746 ↔ P 2035959713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 111, value 2. -/
theorem cell7_meet : iter 111 226217746 = iter 111 2035959713 := by
  decide +kernel
/-- Cell 8 at j = 1534: u = 419 + 1534*512 = 785827, B = 452636434, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 452636434 = 1 ∧ iter 94 4073727905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 452636434 ↔ P 4073727905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 50979098. -/
theorem cell8_meet : iter 19 452636434 = iter 19 4073727905 := by
  decide +kernel
/-- Cell 9 at j = 1534: u = 675 + 1534*1024 = 1571491, B = 905178898, arrivals 95/95. -/
theorem cell9_arrivals :
    iter 95 905178898 = 1 ∧ iter 95 8146610081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905178898 ↔ P 8146610081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 44, value 1614665. -/
theorem cell9_meet : iter 44 905178898 = iter 44 8146610081 := by
  decide +kernel
/-- Cell 10 at j = 1534: u = 163 + 1534*2048 = 3141795, B = 1809674002, arrivals 115/161. -/
theorem cell10_arrivals :
    iter 115 1809674002 = 1 ∧ iter 161 16287066017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1809674002 ↔ P 16287066017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 1809674002 = iter 160 16287066017 := by
  decide +kernel
/-- Cell 11 at j = 1534: u = 1187 + 1534*4096 = 6284451, B = 3619843858, arrivals 124/100. -/
theorem cell11_arrivals :
    iter 124 3619843858 = 1 ∧ iter 100 32578594721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3619843858 ↔ P 32578594721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 123, value 2. -/
theorem cell11_meet : iter 123 3619843858 = iter 123 32578594721 := by
  decide +kernel
/-- Cell 12 at j = 1534: u = 7331 + 1534*8192 = 12573859, B = 7242542866, arrivals 98/163. -/
theorem cell12_arrivals :
    iter 98 7242542866 = 1 ∧ iter 163 65182885793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7242542866 ↔ P 65182885793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7242542866 ≠ iter k 65182885793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1534: u = 3235 + 1534*16384 = 25136291, B = 14478503698, arrivals 102/102. -/
theorem cell13_arrivals :
    iter 102 14478503698 = 1 ∧ iter 102 130306533281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14478503698 ↔ P 130306533281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 60, value 7756805. -/
theorem cell13_meet : iter 60 14478503698 = iter 60 130306533281 := by
  decide +kernel
/-- Cell 14 at j = 1534: u = 11427 + 1534*32768 = 50277539, B = 28959862546, arrivals 127/127. -/
theorem cell14_arrivals :
    iter 127 28959862546 = 1 ∧ iter 127 260638762913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28959862546 ↔ P 260638762913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 84, value 6068. -/
theorem cell14_meet : iter 84 28959862546 = iter 84 260638762913 := by
  decide +kernel
/-- Cell 16 at j = 1534: u = 27811 + 1534*131072 = 201092259, B = 115829141266, arrivals 197/167. -/
theorem cell16_arrivals :
    iter 197 115829141266 = 1 ∧ iter 167 1042462271393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115829141266 ↔ P 1042462271393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 196, value 2. -/
theorem cell16_meet : iter 196 115829141266 = iter 196 1042462271393 := by
  decide +kernel
/-- Cell 17 at j = 1534: u = 224419 + 1534*262144 = 402353315, B = 231755509522, arrivals 187/160. -/
theorem cell17_arrivals :
    iter 187 231755509522 = 1 ∧ iter 160 2085799585697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231755509522 ↔ P 2085799585697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 231755509522 ≠ iter k 2085799585697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1534: u = 93347 + 1534*524288 = 804351139, B = 463306256146, arrivals 123/272. -/
theorem cell18_arrivals :
    iter 123 463306256146 = 1 ∧ iter 272 4169756305313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463306256146 ↔ P 4169756305313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 463306256146 ≠ iter k 4169756305313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1534: u = 409824419 + 1534*452984832 = 695288556707, B = 400486208663314, arrivals 212/188. -/
theorem cell28_arrivals :
    iter 212 400486208663314 = 1 ∧ iter 188 3604375877969825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400486208663314 ↔ P 3604375877969825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 211, value 2. -/
theorem cell28_meet : iter 211 400486208663314 = iter 211 3604375877969825 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1534: [0, 5, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1767250 ≠ iter k 15905249 ∧
    iter k 56551186 ≠ iter k 508960673 ∧
    iter k 7242542866 ≠ iter k 65182885793 ∧
    iter k 231755509522 ≠ iter k 2085799585697 ∧
    iter k 463306256146 ≠ iter k 4169756305313 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1534
