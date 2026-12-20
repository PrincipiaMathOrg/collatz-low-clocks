set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 173.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 173, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 173 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 173.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ173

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










/-- Cell 0 at j = 173: u = 0 + 173*2 = 346, B = 199378, arrivals 67/86. -/
theorem cell0_arrivals :
    iter 67 199378 = 1 ∧ iter 86 1794401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199378 ↔ P 1794401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 199378 ≠ iter k 1794401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 173: u = 1 + 173*4 = 693, B = 399250, arrivals 79/87. -/
theorem cell1_arrivals :
    iter 79 399250 = 1 ∧ iter 87 3593249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399250 ↔ P 3593249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 86, value 2. -/
theorem cell1_meet : iter 86 399250 = iter 86 3593249 := by
  decide +kernel
/-- Cell 2 at j = 173: u = 7 + 173*8 = 1391, B = 801298, arrivals 80/118. -/
theorem cell2_arrivals :
    iter 80 801298 = 1 ∧ iter 118 7211681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 801298 ↔ P 7211681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 117, value 2. -/
theorem cell2_meet : iter 117 801298 = iter 117 7211681 := by
  decide +kernel
/-- Cell 3 at j = 173: u = 11 + 173*16 = 2779, B = 1600786, arrivals 70/81. -/
theorem cell3_arrivals :
    iter 70 1600786 = 1 ∧ iter 81 14407073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1600786 ↔ P 14407073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1600786 ≠ iter k 14407073 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 173: u = 19 + 173*32 = 5555, B = 3199762, arrivals 98/66. -/
theorem cell4_arrivals :
    iter 98 3199762 = 1 ∧ iter 66 28797857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3199762 ↔ P 28797857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 2. -/
theorem cell4_meet : iter 97 3199762 = iter 97 28797857 := by
  decide +kernel
/-- Cell 5 at j = 173: u = 3 + 173*64 = 11075, B = 6379282, arrivals 99/102. -/
theorem cell5_arrivals :
    iter 99 6379282 = 1 ∧ iter 102 57413537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6379282 ↔ P 57413537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 6379282 ≠ iter k 57413537 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 173: u = 99 + 173*128 = 22243, B = 12812050, arrivals 138/119. -/
theorem cell6_arrivals :
    iter 138 12812050 = 1 ∧ iter 119 115308449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12812050 ↔ P 115308449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 12812050 ≠ iter k 115308449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 173: u = 35 + 173*256 = 44323, B = 25530130, arrivals 131/215. -/
theorem cell7_arrivals :
    iter 131 25530130 = 1 ∧ iter 215 229771169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25530130 ↔ P 229771169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 214, value 2. -/
theorem cell7_meet : iter 214 25530130 = iter 214 229771169 := by
  decide +kernel
/-- Cell 8 at j = 173: u = 419 + 173*512 = 88995, B = 51261202, arrivals 159/159. -/
theorem cell8_arrivals :
    iter 159 51261202 = 1 ∧ iter 159 461350817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51261202 ↔ P 461350817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 93, value 47. -/
theorem cell8_meet : iter 93 51261202 = iter 93 461350817 := by
  decide +kernel
/-- Cell 9 at j = 173: u = 675 + 173*1024 = 177827, B = 102428434, arrivals 133/152. -/
theorem cell9_arrivals :
    iter 133 102428434 = 1 ∧ iter 152 921855905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102428434 ↔ P 921855905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 102428434 ≠ iter k 921855905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 173: u = 163 + 173*2048 = 354467, B = 204173074, arrivals 96/180. -/
theorem cell10_arrivals :
    iter 96 204173074 = 1 ∧ iter 180 1837557665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204173074 ↔ P 1837557665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 204173074 = iter 179 1837557665 := by
  decide +kernel
/-- Cell 11 at j = 173: u = 1187 + 173*4096 = 709795, B = 408842002, arrivals 154/181. -/
theorem cell11_arrivals :
    iter 154 408842002 = 1 ∧ iter 181 3679578017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408842002 ↔ P 3679578017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 408842002 ≠ iter k 3679578017 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 173: u = 7331 + 173*8192 = 1424547, B = 820539154, arrivals 74/128. -/
theorem cell12_arrivals :
    iter 74 820539154 = 1 ∧ iter 128 7384852385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820539154 ↔ P 7384852385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 127, value 2. -/
theorem cell12_meet : iter 127 820539154 = iter 127 7384852385 := by
  decide +kernel
/-- Cell 13 at j = 173: u = 3235 + 173*16384 = 2837667, B = 1634496274, arrivals 107/159. -/
theorem cell13_arrivals :
    iter 107 1634496274 = 1 ∧ iter 159 14710466465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1634496274 ↔ P 14710466465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 158, value 2. -/
theorem cell13_meet : iter 158 1634496274 = iter 158 14710466465 := by
  decide +kernel
/-- Cell 14 at j = 173: u = 11427 + 173*32768 = 5680291, B = 3271847698, arrivals 249/100. -/
theorem cell14_arrivals :
    iter 249 3271847698 = 1 ∧ iter 100 29446629281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3271847698 ↔ P 29446629281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3271847698 ≠ iter k 29446629281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 173: u = 27811 + 173*131072 = 22703267, B = 13077081874, arrivals 205/162. -/
theorem cell16_arrivals :
    iter 205 13077081874 = 1 ∧ iter 162 117693736865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13077081874 ↔ P 117693736865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 13077081874 ≠ iter k 117693736865 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 173: u = 224419 + 173*262144 = 45575331, B = 26251390738, arrivals 130/130. -/
theorem cell17_arrivals :
    iter 130 26251390738 = 1 ∧ iter 130 236262516641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26251390738 ↔ P 236262516641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 95, value 158579. -/
theorem cell17_meet : iter 95 26251390738 = iter 95 236262516641 := by
  decide +kernel
/-- Cell 18 at j = 173: u = 93347 + 173*524288 = 90795171, B = 52298018578, arrivals 164/169. -/
theorem cell18_arrivals :
    iter 164 52298018578 = 1 ∧ iter 169 470682167201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52298018578 ↔ P 470682167201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 52298018578 ≠ iter k 470682167201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 173: u = 409824419 + 173*452984832 = 78776200355, B = 45375091404562, arrivals 139/212. -/
theorem cell28_arrivals :
    iter 139 45375091404562 = 1 ∧ iter 212 408375822641057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45375091404562 ↔ P 408375822641057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 45375091404562 ≠ iter k 408375822641057 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 173: [0, 3, 5, 6, 9, 11, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 199378 ≠ iter k 1794401 ∧
    iter k 1600786 ≠ iter k 14407073 ∧
    iter k 6379282 ≠ iter k 57413537 ∧
    iter k 12812050 ≠ iter k 115308449 ∧
    iter k 102428434 ≠ iter k 921855905 ∧
    iter k 408842002 ≠ iter k 3679578017 ∧
    iter k 3271847698 ≠ iter k 29446629281 ∧
    iter k 13077081874 ≠ iter k 117693736865 ∧
    iter k 52298018578 ≠ iter k 470682167201 ∧
    iter k 45375091404562 ≠ iter k 408375822641057 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ173
