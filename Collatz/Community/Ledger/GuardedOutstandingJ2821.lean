set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2821.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2821, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2821 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2821.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2821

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










/-- Cell 0 at j = 2821: u = 0 + 2821*2 = 5642, B = 3249874, arrivals 136/101. -/
theorem cell0_arrivals :
    iter 136 3249874 = 1 ∧ iter 101 29248865 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3249874 ↔ P 29248865 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3249874 ≠ iter k 29248865 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2821: u = 1 + 2821*4 = 11285, B = 6500242, arrivals 156/164. -/
theorem cell1_arrivals :
    iter 156 6500242 = 1 ∧ iter 164 58502177 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6500242 ↔ P 58502177 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6500242 = iter 163 58502177 := by
  decide +kernel
/-- Cell 2 at j = 2821: u = 7 + 2821*8 = 22575, B = 13003282, arrivals 138/149. -/
theorem cell2_arrivals :
    iter 138 13003282 = 1 ∧ iter 149 117029537 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13003282 ↔ P 117029537 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13003282 ≠ iter k 117029537 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2821: u = 11 + 2821*16 = 45147, B = 26004754, arrivals 134/120. -/
theorem cell3_arrivals :
    iter 134 26004754 = 1 ∧ iter 120 234042785 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26004754 ↔ P 234042785 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 26004754 = iter 133 234042785 := by
  decide +kernel
/-- Cell 4 at j = 2821: u = 19 + 2821*32 = 90291, B = 52007698, arrivals 105/121. -/
theorem cell4_arrivals :
    iter 105 52007698 = 1 ∧ iter 121 468069281 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52007698 ↔ P 468069281 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 52007698 = iter 120 468069281 := by
  decide +kernel
/-- Cell 5 at j = 2821: u = 3 + 2821*64 = 180547, B = 103995154, arrivals 160/225. -/
theorem cell5_arrivals :
    iter 160 103995154 = 1 ∧ iter 225 935956385 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103995154 ↔ P 935956385 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 103995154 ≠ iter k 935956385 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2821: u = 99 + 2821*128 = 361187, B = 208043794, arrivals 123/134. -/
theorem cell6_arrivals :
    iter 123 208043794 = 1 ∧ iter 134 1872394145 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208043794 ↔ P 1872394145 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 208043794 ≠ iter k 1872394145 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2821: u = 35 + 2821*256 = 722211, B = 415993618, arrivals 170/238. -/
theorem cell7_arrivals :
    iter 170 415993618 = 1 ∧ iter 238 3743942561 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415993618 ↔ P 3743942561 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 237, value 2. -/
theorem cell7_meet : iter 237 415993618 = iter 237 3743942561 := by
  decide +kernel
/-- Cell 8 at j = 2821: u = 419 + 2821*512 = 1444771, B = 832188178, arrivals 125/171. -/
theorem cell8_arrivals :
    iter 125 832188178 = 1 ∧ iter 171 7489693601 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832188178 ↔ P 7489693601 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 832188178 = iter 170 7489693601 := by
  decide +kernel
/-- Cell 9 at j = 2821: u = 675 + 2821*1024 = 2889379, B = 1664282386, arrivals 126/267. -/
theorem cell9_arrivals :
    iter 126 1664282386 = 1 ∧ iter 267 14978541473 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1664282386 ↔ P 14978541473 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1664282386 ≠ iter k 14978541473 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2821: u = 163 + 2821*2048 = 5777571, B = 3327880978, arrivals 111/173. -/
theorem cell10_arrivals :
    iter 111 3327880978 = 1 ∧ iter 173 29950928801 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3327880978 ↔ P 29950928801 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3327880978 = iter 172 29950928801 := by
  decide +kernel
/-- Cell 11 at j = 2821: u = 1187 + 2821*4096 = 11556003, B = 6656257810, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 6656257810 = 1 ∧ iter 128 59906320289 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6656257810 ↔ P 59906320289 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 84, value 112961. -/
theorem cell11_meet : iter 84 6656257810 = iter 84 59906320289 := by
  decide +kernel
/-- Cell 12 at j = 2821: u = 7331 + 2821*8192 = 23116963, B = 13315370770, arrivals 175/159. -/
theorem cell12_arrivals :
    iter 175 13315370770 = 1 ∧ iter 159 119838336929 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13315370770 ↔ P 119838336929 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 13315370770 = iter 174 119838336929 := by
  decide +kernel
/-- Cell 13 at j = 2821: u = 3235 + 2821*16384 = 46222499, B = 26624159506, arrivals 149/114. -/
theorem cell13_arrivals :
    iter 149 26624159506 = 1 ∧ iter 114 239617435553 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26624159506 ↔ P 239617435553 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26624159506 ≠ iter k 239617435553 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2821: u = 11427 + 2821*32768 = 92449955, B = 53251174162, arrivals 169/272. -/
theorem cell14_arrivals :
    iter 169 53251174162 = 1 ∧ iter 272 479260567457 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53251174162 ↔ P 479260567457 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53251174162 ≠ iter k 479260567457 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2821: u = 27811 + 2821*131072 = 369781923, B = 212994387730, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 212994387730 = 1 ∧ iter 179 1916949489569 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212994387730 ↔ P 1916949489569 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 124, value 3827. -/
theorem cell16_meet : iter 124 212994387730 = iter 124 1916949489569 := by
  decide +kernel
/-- Cell 17 at j = 2821: u = 224419 + 2821*262144 = 739732643, B = 426086002450, arrivals 118/134. -/
theorem cell17_arrivals :
    iter 118 426086002450 = 1 ∧ iter 134 3834774022049 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426086002450 ↔ P 3834774022049 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 426086002450 = iter 133 3834774022049 := by
  decide +kernel
/-- Cell 18 at j = 2821: u = 93347 + 2821*524288 = 1479109795, B = 851967242002, arrivals 181/181. -/
theorem cell18_arrivals :
    iter 181 851967242002 = 1 ∧ iter 181 7667705178017 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851967242002 ↔ P 7667705178017 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 159, value 173. -/
theorem cell18_meet : iter 159 851967242002 = iter 159 7667705178017 := by
  decide +kernel
/-- Cell 28 at j = 2821: u = 409824419 + 2821*452984832 = 1278280035491, B = 736289300442898, arrivals 254/224. -/
theorem cell28_arrivals :
    iter 254 736289300442898 = 1 ∧ iter 224 6626603703986081 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736289300442898 ↔ P 6626603703986081 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 253, value 2. -/
theorem cell28_meet : iter 253 736289300442898 = iter 253 6626603703986081 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2821: [0, 2, 5, 6, 9, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3249874 ≠ iter k 29248865 ∧
    iter k 13003282 ≠ iter k 117029537 ∧
    iter k 103995154 ≠ iter k 935956385 ∧
    iter k 208043794 ≠ iter k 1872394145 ∧
    iter k 1664282386 ≠ iter k 14978541473 ∧
    iter k 26624159506 ≠ iter k 239617435553 ∧
    iter k 53251174162 ≠ iter k 479260567457 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2821
