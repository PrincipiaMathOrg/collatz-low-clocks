set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4047.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4047, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4047 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4047.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4047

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










/-- Cell 0 at j = 4047: u = 0 + 4047*2 = 8094, B = 4662226, arrivals 127/173. -/
theorem cell0_arrivals :
    iter 127 4662226 = 1 ∧ iter 173 41960033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4662226 ↔ P 41960033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 172, value 2. -/
theorem cell0_meet : iter 172 4662226 = iter 172 41960033 := by
  decide +kernel
/-- Cell 1 at j = 4047: u = 1 + 4047*4 = 16189, B = 9324946, arrivals 128/174. -/
theorem cell1_arrivals :
    iter 128 9324946 = 1 ∧ iter 174 83924513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9324946 ↔ P 83924513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 173, value 2. -/
theorem cell1_meet : iter 173 9324946 = iter 173 83924513 := by
  decide +kernel
/-- Cell 2 at j = 4047: u = 7 + 4047*8 = 32383, B = 18652690, arrivals 194/129. -/
theorem cell2_arrivals :
    iter 194 18652690 = 1 ∧ iter 129 167874209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18652690 ↔ P 167874209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18652690 ≠ iter k 167874209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4047: u = 11 + 4047*16 = 64763, B = 37303570, arrivals 84/111. -/
theorem cell3_arrivals :
    iter 84 37303570 = 1 ∧ iter 111 335732129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37303570 ↔ P 335732129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 37303570 ≠ iter k 335732129 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4047: u = 19 + 4047*32 = 129523, B = 74605330, arrivals 177/177. -/
theorem cell4_arrivals :
    iter 177 74605330 = 1 ∧ iter 177 671447969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74605330 ↔ P 671447969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 30, value 996986. -/
theorem cell4_meet : iter 30 74605330 = iter 30 671447969 := by
  decide +kernel
/-- Cell 5 at j = 4047: u = 3 + 4047*64 = 259011, B = 149190418, arrivals 143/124. -/
theorem cell5_arrivals :
    iter 143 149190418 = 1 ∧ iter 124 1342713761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149190418 ↔ P 1342713761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149190418 ≠ iter k 1342713761 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4047: u = 99 + 4047*128 = 518115, B = 298434322, arrivals 198/133. -/
theorem cell6_arrivals :
    iter 198 298434322 = 1 ∧ iter 133 2685908897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298434322 ↔ P 2685908897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 298434322 ≠ iter k 2685908897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 4047: u = 35 + 4047*256 = 1036067, B = 596774674, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 596774674 = 1 ∧ iter 145 5370972065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596774674 ↔ P 5370972065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 134425919. -/
theorem cell7_meet : iter 18 596774674 = iter 18 5370972065 := by
  decide +kernel
/-- Cell 8 at j = 4047: u = 419 + 4047*512 = 2072483, B = 1193750290, arrivals 192/173. -/
theorem cell8_arrivals :
    iter 192 1193750290 = 1 ∧ iter 173 10743752609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193750290 ↔ P 10743752609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1193750290 ≠ iter k 10743752609 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4047: u = 675 + 4047*1024 = 4144803, B = 2387406610, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2387406610 = 1 ∧ iter 136 21486659489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2387406610 ↔ P 21486659489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 3206. -/
theorem cell9_meet : iter 94 2387406610 = iter 94 21486659489 := by
  decide +kernel
/-- Cell 10 at j = 4047: u = 163 + 4047*2048 = 8288419, B = 4774129426, arrivals 183/148. -/
theorem cell10_arrivals :
    iter 183 4774129426 = 1 ∧ iter 148 42967164833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4774129426 ↔ P 42967164833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4774129426 ≠ iter k 42967164833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4047: u = 1187 + 4047*4096 = 16577699, B = 9548754706, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 9548754706 = 1 ∧ iter 176 85938792353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9548754706 ↔ P 85938792353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 8516567. -/
theorem cell11_meet : iter 45 9548754706 = iter 45 85938792353 := by
  decide +kernel
/-- Cell 12 at j = 4047: u = 7331 + 4047*8192 = 33160355, B = 19100364562, arrivals 139/242. -/
theorem cell12_arrivals :
    iter 139 19100364562 = 1 ∧ iter 242 171903281057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19100364562 ↔ P 171903281057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19100364562 ≠ iter k 171903281057 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4047: u = 3235 + 4047*16384 = 66309283, B = 38194147090, arrivals 151/205. -/
theorem cell13_arrivals :
    iter 151 38194147090 = 1 ∧ iter 205 343747323809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38194147090 ↔ P 343747323809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 38194147090 = iter 204 343747323809 := by
  decide +kernel
/-- Cell 14 at j = 4047: u = 11427 + 4047*32768 = 132623523, B = 76391149330, arrivals 201/201. -/
theorem cell14_arrivals :
    iter 201 76391149330 = 1 ∧ iter 201 687520343969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76391149330 ↔ P 687520343969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 5348. -/
theorem cell14_meet : iter 168 76391149330 = iter 168 687520343969 := by
  decide +kernel
/-- Cell 16 at j = 4047: u = 27811 + 4047*131072 = 530476195, B = 305554288402, arrivals 119/151. -/
theorem cell16_arrivals :
    iter 119 305554288402 = 1 ∧ iter 151 2749988595617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305554288402 ↔ P 2749988595617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 305554288402 = iter 150 2749988595617 := by
  decide +kernel
/-- Cell 17 at j = 4047: u = 224419 + 4047*262144 = 1061121187, B = 611205803794, arrivals 98/220. -/
theorem cell17_arrivals :
    iter 98 611205803794 = 1 ∧ iter 220 5500852234145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611205803794 ↔ P 5500852234145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 611205803794 = iter 219 5500852234145 := by
  decide +kernel
/-- Cell 18 at j = 4047: u = 93347 + 4047*524288 = 2121886883, B = 1222206844690, arrivals 126/126. -/
theorem cell18_arrivals :
    iter 126 1222206844690 = 1 ∧ iter 126 10999861602209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1222206844690 ↔ P 10999861602209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 6062897. -/
theorem cell18_meet : iter 62 1222206844690 = iter 62 10999861602209 := by
  decide +kernel
/-- Cell 28 at j = 4047: u = 409824419 + 4047*452984832 = 1833639439523, B = 1056176317165330, arrivals 234/210. -/
theorem cell28_arrivals :
    iter 234 1056176317165330 = 1 ∧ iter 210 9505586854487969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056176317165330 ↔ P 9505586854487969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1056176317165330 = iter 233 9505586854487969 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 4047: [2, 3, 5, 6, 8, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18652690 ≠ iter k 167874209 ∧
    iter k 37303570 ≠ iter k 335732129 ∧
    iter k 149190418 ≠ iter k 1342713761 ∧
    iter k 298434322 ≠ iter k 2685908897 ∧
    iter k 1193750290 ≠ iter k 10743752609 ∧
    iter k 4774129426 ≠ iter k 42967164833 ∧
    iter k 19100364562 ≠ iter k 171903281057 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ4047
