set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3091.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3091, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3091 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3091.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3091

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










/-- Cell 0 at j = 3091: u = 0 + 3091*2 = 6182, B = 3560914, arrivals 98/68. -/
theorem cell0_arrivals :
    iter 98 3560914 = 1 ∧ iter 68 32048225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3560914 ↔ P 32048225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 3560914 = iter 97 32048225 := by
  decide +kernel
/-- Cell 1 at j = 3091: u = 1 + 3091*4 = 12365, B = 7122322, arrivals 99/83. -/
theorem cell1_arrivals :
    iter 99 7122322 = 1 ∧ iter 83 64100897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7122322 ↔ P 64100897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 7122322 = iter 98 64100897 := by
  decide +kernel
/-- Cell 2 at j = 3091: u = 7 + 3091*8 = 24735, B = 14247442, arrivals 100/219. -/
theorem cell2_arrivals :
    iter 100 14247442 = 1 ∧ iter 219 128226977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14247442 ↔ P 128226977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14247442 ≠ iter k 128226977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3091: u = 11 + 3091*16 = 49467, B = 28493074, arrivals 101/117. -/
theorem cell3_arrivals :
    iter 101 28493074 = 1 ∧ iter 117 256437665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28493074 ↔ P 256437665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 28493074 = iter 116 256437665 := by
  decide +kernel
/-- Cell 4 at j = 3091: u = 19 + 3091*32 = 98931, B = 56984338, arrivals 118/251. -/
theorem cell4_arrivals :
    iter 118 56984338 = 1 ∧ iter 251 512859041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56984338 ↔ P 512859041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 56984338 ≠ iter k 512859041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3091: u = 3 + 3091*64 = 197827, B = 113948434, arrivals 176/222. -/
theorem cell5_arrivals :
    iter 176 113948434 = 1 ∧ iter 222 1025535905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113948434 ↔ P 1025535905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 221, value 2. -/
theorem cell5_meet : iter 221 113948434 = iter 221 1025535905 := by
  decide +kernel
/-- Cell 6 at j = 3091: u = 99 + 3091*128 = 395747, B = 227950354, arrivals 177/88. -/
theorem cell6_arrivals :
    iter 177 227950354 = 1 ∧ iter 88 2051553185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 227950354 ↔ P 2051553185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 227950354 ≠ iter k 2051553185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3091: u = 35 + 3091*256 = 791331, B = 455806738, arrivals 197/197. -/
theorem cell7_arrivals :
    iter 197 455806738 = 1 ∧ iter 197 4102260641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455806738 ↔ P 4102260641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 154008479. -/
theorem cell7_meet : iter 19 455806738 = iter 19 4102260641 := by
  decide +kernel
/-- Cell 8 at j = 3091: u = 419 + 3091*512 = 1583011, B = 911814418, arrivals 122/90. -/
theorem cell8_arrivals :
    iter 122 911814418 = 1 ∧ iter 90 8206329761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 911814418 ↔ P 8206329761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 121, value 2. -/
theorem cell8_meet : iter 121 911814418 = iter 121 8206329761 := by
  decide +kernel
/-- Cell 9 at j = 3091: u = 675 + 3091*1024 = 3165859, B = 1823534866, arrivals 134/161. -/
theorem cell9_arrivals :
    iter 134 1823534866 = 1 ∧ iter 161 16411813793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1823534866 ↔ P 16411813793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1823534866 ≠ iter k 16411813793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3091: u = 163 + 3091*2048 = 6330531, B = 3646385938, arrivals 181/227. -/
theorem cell10_arrivals :
    iter 181 3646385938 = 1 ∧ iter 227 32817473441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3646385938 ↔ P 32817473441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 226, value 2. -/
theorem cell10_meet : iter 226 3646385938 = iter 226 32817473441 := by
  decide +kernel
/-- Cell 11 at j = 3091: u = 1187 + 3091*4096 = 12661923, B = 7293267730, arrivals 109/109. -/
theorem cell11_arrivals :
    iter 109 7293267730 = 1 ∧ iter 109 65639409569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7293267730 ↔ P 65639409569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 8232752. -/
theorem cell11_meet : iter 51 7293267730 = iter 51 65639409569 := by
  decide +kernel
/-- Cell 12 at j = 3091: u = 7331 + 3091*8192 = 25328803, B = 14589390610, arrivals 156/202. -/
theorem cell12_arrivals :
    iter 156 14589390610 = 1 ∧ iter 202 131304515489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14589390610 ↔ P 131304515489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 201, value 2. -/
theorem cell12_meet : iter 201 14589390610 = iter 201 131304515489 := by
  decide +kernel
/-- Cell 13 at j = 3091: u = 3235 + 3091*16384 = 50646179, B = 29172199186, arrivals 279/184. -/
theorem cell13_arrivals :
    iter 279 29172199186 = 1 ∧ iter 184 262549792673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29172199186 ↔ P 262549792673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29172199186 ≠ iter k 262549792673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3091: u = 11427 + 3091*32768 = 101297315, B = 58347253522, arrivals 96/147. -/
theorem cell14_arrivals :
    iter 96 58347253522 = 1 ∧ iter 147 525125281697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58347253522 ↔ P 525125281697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58347253522 ≠ iter k 525125281697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3091: u = 27811 + 3091*131072 = 405171363, B = 233378705170, arrivals 187/187. -/
theorem cell16_arrivals :
    iter 187 233378705170 = 1 ∧ iter 187 2100408346529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233378705170 ↔ P 2100408346529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 146191277. -/
theorem cell16_meet : iter 36 233378705170 = iter 36 2100408346529 := by
  decide +kernel
/-- Cell 17 at j = 3091: u = 224419 + 3091*262144 = 810511523, B = 466854637330, arrivals 150/234. -/
theorem cell17_arrivals :
    iter 150 466854637330 = 1 ∧ iter 234 4201691735969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466854637330 ↔ P 4201691735969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 466854637330 = iter 233 4201691735969 := by
  decide +kernel
/-- Cell 18 at j = 3091: u = 93347 + 3091*524288 = 1620667555, B = 933504511762, arrivals 197/273. -/
theorem cell18_arrivals :
    iter 197 933504511762 = 1 ∧ iter 273 8401540605857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 933504511762 ↔ P 8401540605857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 272, value 2. -/
theorem cell18_meet : iter 272 933504511762 = iter 272 8401540605857 := by
  decide +kernel
/-- Cell 28 at j = 3091: u = 409824419 + 3091*452984832 = 1400585940131, B = 806737501515538, arrivals 221/221. -/
theorem cell28_arrivals :
    iter 221 806737501515538 = 1 ∧ iter 221 7260637513639841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 806737501515538 ↔ P 7260637513639841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 205129307972. -/
theorem cell28_meet : iter 69 806737501515538 = iter 69 7260637513639841 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3091: [2, 4, 6, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14247442 ≠ iter k 128226977 ∧
    iter k 56984338 ≠ iter k 512859041 ∧
    iter k 227950354 ≠ iter k 2051553185 ∧
    iter k 1823534866 ≠ iter k 16411813793 ∧
    iter k 29172199186 ≠ iter k 262549792673 ∧
    iter k 58347253522 ≠ iter k 525125281697 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3091
