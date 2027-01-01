set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3051.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3051, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3051 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3051.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3051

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










/-- Cell 0 at j = 3051: u = 0 + 3051*2 = 6102, B = 3514834, arrivals 68/101. -/
theorem cell0_arrivals :
    iter 68 3514834 = 1 ∧ iter 101 31633505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3514834 ↔ P 31633505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3514834 ≠ iter k 31633505 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3051: u = 1 + 3051*4 = 12205, B = 7030162, arrivals 118/191. -/
theorem cell1_arrivals :
    iter 118 7030162 = 1 ∧ iter 191 63271457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7030162 ↔ P 63271457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7030162 ≠ iter k 63271457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3051: u = 7 + 3051*8 = 24415, B = 14063122, arrivals 89/89. -/
theorem cell2_arrivals :
    iter 89 14063122 = 1 ∧ iter 89 126568097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14063122 ↔ P 126568097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 79, value 11. -/
theorem cell2_meet : iter 79 14063122 = iter 79 126568097 := by
  decide +kernel
/-- Cell 3 at j = 3051: u = 11 + 3051*16 = 48827, B = 28124434, arrivals 174/174. -/
theorem cell3_arrivals :
    iter 174 28124434 = 1 ∧ iter 174 253119905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28124434 ↔ P 253119905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 45, value 6095483. -/
theorem cell3_meet : iter 45 28124434 = iter 45 253119905 := by
  decide +kernel
/-- Cell 4 at j = 3051: u = 19 + 3051*32 = 97651, B = 56247058, arrivals 91/121. -/
theorem cell4_arrivals :
    iter 91 56247058 = 1 ∧ iter 121 506223521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56247058 ↔ P 506223521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 56247058 = iter 120 506223521 := by
  decide +kernel
/-- Cell 5 at j = 3051: u = 3 + 3051*64 = 195267, B = 112473874, arrivals 106/111. -/
theorem cell5_arrivals :
    iter 106 112473874 = 1 ∧ iter 111 1012264865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112473874 ↔ P 1012264865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112473874 ≠ iter k 1012264865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3051: u = 99 + 3051*128 = 390627, B = 225001234, arrivals 139/123. -/
theorem cell6_arrivals :
    iter 139 225001234 = 1 ∧ iter 123 2025011105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225001234 ↔ P 2025011105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 225001234 = iter 138 2025011105 := by
  decide +kernel
/-- Cell 7 at j = 3051: u = 35 + 3051*256 = 781091, B = 449908498, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 449908498 = 1 ∧ iter 94 4049176481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 449908498 ↔ P 4049176481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 228023363. -/
theorem cell7_meet : iter 20 449908498 = iter 20 4049176481 := by
  decide +kernel
/-- Cell 8 at j = 3051: u = 419 + 3051*512 = 1562531, B = 900017938, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 900017938 = 1 ∧ iter 125 8100161441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 900017938 ↔ P 8100161441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 45, value 802730. -/
theorem cell8_meet : iter 45 900017938 = iter 45 8100161441 := by
  decide +kernel
/-- Cell 9 at j = 3051: u = 675 + 3051*1024 = 3124899, B = 1799941906, arrivals 142/180. -/
theorem cell9_arrivals :
    iter 142 1799941906 = 1 ∧ iter 180 16199477153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1799941906 ↔ P 16199477153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 179, value 2. -/
theorem cell9_meet : iter 179 1799941906 = iter 179 16199477153 := by
  decide +kernel
/-- Cell 10 at j = 3051: u = 163 + 3051*2048 = 6248611, B = 3599200018, arrivals 116/208. -/
theorem cell10_arrivals :
    iter 116 3599200018 = 1 ∧ iter 208 32392800161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3599200018 ↔ P 32392800161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3599200018 = iter 207 32392800161 := by
  decide +kernel
/-- Cell 11 at j = 3051: u = 1187 + 3051*4096 = 12498083, B = 7198895890, arrivals 201/228. -/
theorem cell11_arrivals :
    iter 201 7198895890 = 1 ∧ iter 228 64790063009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7198895890 ↔ P 64790063009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7198895890 ≠ iter k 64790063009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3051: u = 7331 + 3051*8192 = 25001123, B = 14400646930, arrivals 202/99. -/
theorem cell12_arrivals :
    iter 202 14400646930 = 1 ∧ iter 99 129605822369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14400646930 ↔ P 129605822369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 14400646930 ≠ iter k 129605822369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3051: u = 3235 + 3051*16384 = 49990819, B = 28794711826, arrivals 146/184. -/
theorem cell13_arrivals :
    iter 146 28794711826 = 1 ∧ iter 184 259152406433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28794711826 ↔ P 259152406433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 28794711826 = iter 183 259152406433 := by
  decide +kernel
/-- Cell 14 at j = 3051: u = 11427 + 3051*32768 = 99986595, B = 57592278802, arrivals 204/147. -/
theorem cell14_arrivals :
    iter 204 57592278802 = 1 ∧ iter 147 518330509217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57592278802 ↔ P 518330509217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57592278802 ≠ iter k 518330509217 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3051: u = 27811 + 3051*131072 = 399928483, B = 230358806290, arrivals 244/149. -/
theorem cell16_arrivals :
    iter 244 230358806290 = 1 ∧ iter 149 2073229256609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230358806290 ↔ P 2073229256609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 230358806290 ≠ iter k 2073229256609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3051: u = 224419 + 3051*262144 = 800025763, B = 460814839570, arrivals 215/215. -/
theorem cell17_arrivals :
    iter 215 460814839570 = 1 ∧ iter 215 4147333556129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460814839570 ↔ P 4147333556129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 158360123. -/
theorem cell17_meet : iter 86 460814839570 = iter 86 4147333556129 := by
  decide +kernel
/-- Cell 18 at j = 3051: u = 93347 + 3051*524288 = 1599696035, B = 921424916242, arrivals 181/151. -/
theorem cell18_arrivals :
    iter 181 921424916242 = 1 ∧ iter 151 8292824246177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921424916242 ↔ P 8292824246177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 921424916242 = iter 180 8292824246177 := by
  decide +kernel
/-- Cell 28 at j = 3051: u = 409824419 + 3051*452984832 = 1382466546851, B = 796300730986258, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 796300730986258 = 1 ∧ iter 221 7166706578876321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 796300730986258 ↔ P 7166706578876321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 152, value 3143. -/
theorem cell28_meet : iter 152 796300730986258 = iter 152 7166706578876321 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3051: [0, 1, 5, 11, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3514834 ≠ iter k 31633505 ∧
    iter k 7030162 ≠ iter k 63271457 ∧
    iter k 112473874 ≠ iter k 1012264865 ∧
    iter k 7198895890 ≠ iter k 64790063009 ∧
    iter k 14400646930 ≠ iter k 129605822369 ∧
    iter k 57592278802 ≠ iter k 518330509217 ∧
    iter k 230358806290 ≠ iter k 2073229256609 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3051
