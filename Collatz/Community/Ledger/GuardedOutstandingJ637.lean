set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 637.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 637, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 637 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 637.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ637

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










/-- Cell 0 at j = 637: u = 0 + 637*2 = 1274, B = 733906, arrivals 61/99. -/
theorem cell0_arrivals :
    iter 61 733906 = 1 ∧ iter 99 6605153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733906 ↔ P 6605153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 98, value 2. -/
theorem cell0_meet : iter 98 733906 = iter 98 6605153 := by
  decide +kernel
/-- Cell 1 at j = 637: u = 1 + 637*4 = 2549, B = 1468306, arrivals 62/211. -/
theorem cell1_arrivals :
    iter 62 1468306 = 1 ∧ iter 211 13214753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1468306 ↔ P 13214753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1468306 ≠ iter k 13214753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 637: u = 7 + 637*8 = 5103, B = 2939410, arrivals 120/112. -/
theorem cell2_arrivals :
    iter 120 2939410 = 1 ∧ iter 112 26454689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2939410 ↔ P 26454689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 119, value 2. -/
theorem cell2_meet : iter 119 2939410 = iter 119 26454689 := by
  decide +kernel
/-- Cell 3 at j = 637: u = 11 + 637*16 = 10203, B = 5877010, arrivals 121/121. -/
theorem cell3_arrivals :
    iter 121 5877010 = 1 ∧ iter 121 52893089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5877010 ↔ P 52893089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 55, value 47. -/
theorem cell3_meet : iter 55 5877010 = iter 55 52893089 := by
  decide +kernel
/-- Cell 4 at j = 637: u = 19 + 637*32 = 20403, B = 11752210, arrivals 103/206. -/
theorem cell4_arrivals :
    iter 103 11752210 = 1 ∧ iter 206 105769889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11752210 ↔ P 105769889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11752210 ≠ iter k 105769889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 637: u = 3 + 637*64 = 40771, B = 23484178, arrivals 123/134. -/
theorem cell5_arrivals :
    iter 123 23484178 = 1 ∧ iter 134 211357601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23484178 ↔ P 211357601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 23484178 ≠ iter k 211357601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 637: u = 99 + 637*128 = 81635, B = 47021842, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 47021842 = 1 ∧ iter 124 423196577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47021842 ↔ P 423196577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 942563. -/
theorem cell6_meet : iter 31 47021842 = iter 31 423196577 := by
  decide +kernel
/-- Cell 7 at j = 637: u = 35 + 637*256 = 163107, B = 93949714, arrivals 144/125. -/
theorem cell7_arrivals :
    iter 144 93949714 = 1 ∧ iter 125 845547425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93949714 ↔ P 845547425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 93949714 ≠ iter k 845547425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 637: u = 419 + 637*512 = 326563, B = 188100370, arrivals 107/88. -/
theorem cell8_arrivals :
    iter 107 188100370 = 1 ∧ iter 88 1692903329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188100370 ↔ P 1692903329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 188100370 ≠ iter k 1692903329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 637: u = 675 + 637*1024 = 652963, B = 376106770, arrivals 108/108. -/
theorem cell9_arrivals :
    iter 108 376106770 = 1 ∧ iter 108 3384960929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376106770 ↔ P 3384960929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 89, value 200. -/
theorem cell9_meet : iter 89 376106770 = iter 89 3384960929 := by
  decide +kernel
/-- Cell 10 at j = 637: u = 163 + 637*2048 = 1304739, B = 751529746, arrivals 139/93. -/
theorem cell10_arrivals :
    iter 139 751529746 = 1 ∧ iter 93 6763767713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 751529746 ↔ P 6763767713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 138, value 2. -/
theorem cell10_meet : iter 138 751529746 = iter 138 6763767713 := by
  decide +kernel
/-- Cell 11 at j = 637: u = 1187 + 637*4096 = 2610339, B = 1503555346, arrivals 167/110. -/
theorem cell11_arrivals :
    iter 167 1503555346 = 1 ∧ iter 110 13531998113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1503555346 ↔ P 13531998113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1503555346 ≠ iter k 13531998113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 637: u = 7331 + 637*8192 = 5225635, B = 3009965842, arrivals 130/114. -/
theorem cell12_arrivals :
    iter 130 3009965842 = 1 ∧ iter 114 27089692577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3009965842 ↔ P 27089692577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 2. -/
theorem cell12_meet : iter 129 3009965842 = iter 129 27089692577 := by
  decide +kernel
/-- Cell 13 at j = 637: u = 3235 + 637*16384 = 10439843, B = 6013349650, arrivals 139/223. -/
theorem cell13_arrivals :
    iter 139 6013349650 = 1 ∧ iter 223 54120146849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6013349650 ↔ P 54120146849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 222, value 2. -/
theorem cell13_meet : iter 222 6013349650 = iter 222 54120146849 := by
  decide +kernel
/-- Cell 14 at j = 637: u = 11427 + 637*32768 = 20884643, B = 12029554450, arrivals 113/170. -/
theorem cell14_arrivals :
    iter 113 12029554450 = 1 ∧ iter 170 108265990049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12029554450 ↔ P 108265990049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 12029554450 ≠ iter k 108265990049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 637: u = 27811 + 637*131072 = 83520675, B = 48107908882, arrivals 115/129. -/
theorem cell16_arrivals :
    iter 115 48107908882 = 1 ∧ iter 129 432971179937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48107908882 ↔ P 432971179937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 2. -/
theorem cell16_meet : iter 128 48107908882 = iter 128 432971179937 := by
  decide +kernel
/-- Cell 17 at j = 637: u = 224419 + 637*262144 = 167210147, B = 96313044754, arrivals 116/116. -/
theorem cell17_arrivals :
    iter 116 96313044754 = 1 ∧ iter 116 866817402785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96313044754 ↔ P 866817402785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 6039980. -/
theorem cell17_meet : iter 52 96313044754 = iter 52 866817402785 := by
  decide +kernel
/-- Cell 18 at j = 637: u = 93347 + 637*524288 = 334064803, B = 192421326610, arrivals 117/131. -/
theorem cell18_arrivals :
    iter 117 192421326610 = 1 ∧ iter 131 1731791939489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192421326610 ↔ P 1731791939489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 130, value 2. -/
theorem cell18_meet : iter 130 192421326610 = iter 130 1731791939489 := by
  decide +kernel
/-- Cell 28 at j = 637: u = 409824419 + 637*452984832 = 288961162403, B = 166441629544210, arrivals 225/206. -/
theorem cell28_arrivals :
    iter 225 166441629544210 = 1 ∧ iter 206 1497974665897889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166441629544210 ↔ P 1497974665897889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 166441629544210 ≠ iter k 1497974665897889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 637: [1, 4, 5, 7, 8, 11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1468306 ≠ iter k 13214753 ∧
    iter k 11752210 ≠ iter k 105769889 ∧
    iter k 23484178 ≠ iter k 211357601 ∧
    iter k 93949714 ≠ iter k 845547425 ∧
    iter k 188100370 ≠ iter k 1692903329 ∧
    iter k 1503555346 ≠ iter k 13531998113 ∧
    iter k 12029554450 ≠ iter k 108265990049 ∧
    iter k 166441629544210 ≠ iter k 1497974665897889 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ637
