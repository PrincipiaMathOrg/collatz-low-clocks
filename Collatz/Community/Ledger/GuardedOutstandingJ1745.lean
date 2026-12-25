set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1745.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1745, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1745 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1745.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1745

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










/-- Cell 0 at j = 1745: u = 0 + 1745*2 = 3490, B = 2010322, arrivals 48/148. -/
theorem cell0_arrivals :
    iter 48 2010322 = 1 ∧ iter 148 18092897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2010322 ↔ P 18092897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2010322 = iter 147 18092897 := by
  decide +kernel
/-- Cell 1 at j = 1745: u = 1 + 1745*4 = 6981, B = 4021138, arrivals 122/149. -/
theorem cell1_arrivals :
    iter 122 4021138 = 1 ∧ iter 149 36190241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4021138 ↔ P 36190241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4021138 ≠ iter k 36190241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1745: u = 7 + 1745*8 = 13967, B = 8045074, arrivals 169/169. -/
theorem cell2_arrivals :
    iter 169 8045074 = 1 ∧ iter 169 72405665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8045074 ↔ P 72405665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 59, value 8621. -/
theorem cell2_meet : iter 59 8045074 = iter 59 72405665 := by
  decide +kernel
/-- Cell 3 at j = 1745: u = 11 + 1745*16 = 27931, B = 16088338, arrivals 124/151. -/
theorem cell3_arrivals :
    iter 124 16088338 = 1 ∧ iter 151 144795041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16088338 ↔ P 144795041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16088338 ≠ iter k 144795041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1745: u = 19 + 1745*32 = 55859, B = 32174866, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 32174866 = 1 ∧ iter 98 289573793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32174866 ↔ P 289573793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 75, value 1154. -/
theorem cell4_meet : iter 75 32174866 = iter 75 289573793 := by
  decide +kernel
/-- Cell 5 at j = 1745: u = 3 + 1745*64 = 111683, B = 64329490, arrivals 115/126. -/
theorem cell5_arrivals :
    iter 115 64329490 = 1 ∧ iter 126 578965409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64329490 ↔ P 578965409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64329490 ≠ iter k 578965409 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1745: u = 99 + 1745*128 = 223459, B = 128712466, arrivals 219/119. -/
theorem cell6_arrivals :
    iter 219 128712466 = 1 ∧ iter 119 1158412193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128712466 ↔ P 1158412193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 128712466 = iter 218 1158412193 := by
  decide +kernel
/-- Cell 7 at j = 1745: u = 35 + 1745*256 = 446755, B = 257330962, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 257330962 = 1 ∧ iter 101 2315978657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257330962 ↔ P 2315978657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 38643230. -/
theorem cell7_meet : iter 17 257330962 = iter 17 2315978657 := by
  decide +kernel
/-- Cell 8 at j = 1745: u = 419 + 1745*512 = 893859, B = 514862866, arrivals 175/110. -/
theorem cell8_arrivals :
    iter 175 514862866 = 1 ∧ iter 110 4633765793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514862866 ↔ P 4633765793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 514862866 ≠ iter k 4633765793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1745: u = 675 + 1745*1024 = 1787555, B = 1029631762, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 1029631762 = 1 ∧ iter 103 9266685857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029631762 ↔ P 9266685857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 153056. -/
theorem cell9_meet : iter 46 1029631762 = iter 46 9266685857 := by
  decide +kernel
/-- Cell 10 at j = 1745: u = 163 + 1745*2048 = 3573923, B = 2058579730, arrivals 139/112. -/
theorem cell10_arrivals :
    iter 139 2058579730 = 1 ∧ iter 112 18527217569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2058579730 ↔ P 18527217569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2058579730 ≠ iter k 18527217569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1745: u = 1187 + 1745*4096 = 7148707, B = 4117655314, arrivals 224/224. -/
theorem cell11_arrivals :
    iter 224 4117655314 = 1 ∧ iter 224 37058897825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4117655314 ↔ P 37058897825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 69642443. -/
theorem cell11_meet : iter 36 4117655314 = iter 36 37058897825 := by
  decide +kernel
/-- Cell 12 at j = 1745: u = 7331 + 1745*8192 = 14302371, B = 8238165778, arrivals 125/187. -/
theorem cell12_arrivals :
    iter 125 8238165778 = 1 ∧ iter 187 74143492001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8238165778 ↔ P 74143492001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8238165778 = iter 186 74143492001 := by
  decide +kernel
/-- Cell 13 at j = 1745: u = 3235 + 1745*16384 = 28593315, B = 16469749522, arrivals 180/126. -/
theorem cell13_arrivals :
    iter 180 16469749522 = 1 ∧ iter 126 148227745697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16469749522 ↔ P 148227745697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 16469749522 = iter 179 148227745697 := by
  decide +kernel
/-- Cell 14 at j = 1745: u = 11427 + 1745*32768 = 57191587, B = 32942354194, arrivals 124/154. -/
theorem cell14_arrivals :
    iter 124 32942354194 = 1 ∧ iter 154 296481187745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32942354194 ↔ P 296481187745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 32942354194 = iter 153 296481187745 := by
  decide +kernel
/-- Cell 16 at j = 1745: u = 27811 + 1745*131072 = 228748451, B = 131759107858, arrivals 145/229. -/
theorem cell16_arrivals :
    iter 145 131759107858 = 1 ∧ iter 229 1185831970721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131759107858 ↔ P 1185831970721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 228, value 2. -/
theorem cell16_meet : iter 228 131759107858 = iter 228 1185831970721 := by
  decide +kernel
/-- Cell 17 at j = 1745: u = 224419 + 1745*262144 = 457665699, B = 263615442706, arrivals 165/165. -/
theorem cell17_arrivals :
    iter 165 263615442706 = 1 ∧ iter 165 2372538984353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263615442706 ↔ P 2372538984353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 48, value 88169816. -/
theorem cell17_meet : iter 48 263615442706 = iter 48 2372538984353 := by
  decide +kernel
/-- Cell 18 at j = 1745: u = 93347 + 1745*524288 = 914975907, B = 527026122514, arrivals 185/166. -/
theorem cell18_arrivals :
    iter 185 527026122514 = 1 ∧ iter 166 4743235102625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 527026122514 ↔ P 4743235102625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 527026122514 ≠ iter k 4743235102625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1745: u = 409824419 + 1745*452984832 = 790868356259, B = 455540173205266, arrivals 190/209. -/
theorem cell28_arrivals :
    iter 190 455540173205266 = 1 ∧ iter 209 4099861558847393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 455540173205266 ↔ P 4099861558847393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 455540173205266 ≠ iter k 4099861558847393 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1745: [1, 3, 5, 8, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4021138 ≠ iter k 36190241 ∧
    iter k 16088338 ≠ iter k 144795041 ∧
    iter k 64329490 ≠ iter k 578965409 ∧
    iter k 514862866 ≠ iter k 4633765793 ∧
    iter k 2058579730 ≠ iter k 18527217569 ∧
    iter k 527026122514 ≠ iter k 4743235102625 ∧
    iter k 455540173205266 ≠ iter k 4099861558847393 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1745
