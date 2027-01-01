set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3659.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3659, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3659 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3659.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3659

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










/-- Cell 0 at j = 3659: u = 0 + 3659*2 = 7318, B = 4215250, arrivals 103/87. -/
theorem cell0_arrivals :
    iter 103 4215250 = 1 ∧ iter 87 37937249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4215250 ↔ P 37937249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 4215250 = iter 102 37937249 := by
  decide +kernel
/-- Cell 1 at j = 3659: u = 1 + 3659*4 = 14637, B = 8430994, arrivals 131/93. -/
theorem cell1_arrivals :
    iter 131 8430994 = 1 ∧ iter 93 75878945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8430994 ↔ P 75878945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 8430994 = iter 130 75878945 := by
  decide +kernel
/-- Cell 2 at j = 3659: u = 7 + 3659*8 = 29279, B = 16864786, arrivals 105/178. -/
theorem cell2_arrivals :
    iter 105 16864786 = 1 ∧ iter 178 151783073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16864786 ↔ P 151783073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16864786 ≠ iter k 151783073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3659: u = 11 + 3659*16 = 58555, B = 33727762, arrivals 114/179. -/
theorem cell3_arrivals :
    iter 114 33727762 = 1 ∧ iter 179 303549857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33727762 ↔ P 303549857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33727762 ≠ iter k 303549857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3659: u = 19 + 3659*32 = 117107, B = 67453714, arrivals 77/145. -/
theorem cell4_arrivals :
    iter 77 67453714 = 1 ∧ iter 145 607083425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67453714 ↔ P 607083425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 144, value 2. -/
theorem cell4_meet : iter 144 67453714 = iter 144 607083425 := by
  decide +kernel
/-- Cell 5 at j = 3659: u = 3 + 3659*64 = 234179, B = 134887186, arrivals 78/97. -/
theorem cell5_arrivals :
    iter 78 134887186 = 1 ∧ iter 97 1213984673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134887186 ↔ P 1213984673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 134887186 ≠ iter k 1213984673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3659: u = 99 + 3659*128 = 468451, B = 269827858, arrivals 163/93. -/
theorem cell6_arrivals :
    iter 163 269827858 = 1 ∧ iter 93 2428450721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269827858 ↔ P 2428450721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 269827858 = iter 162 2428450721 := by
  decide +kernel
/-- Cell 7 at j = 3659: u = 35 + 3659*256 = 936739, B = 539561746, arrivals 278/80. -/
theorem cell7_arrivals :
    iter 278 539561746 = 1 ∧ iter 80 4856055713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539561746 ↔ P 4856055713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 277, value 2. -/
theorem cell7_meet : iter 277 539561746 = iter 277 4856055713 := by
  decide +kernel
/-- Cell 8 at j = 3659: u = 419 + 3659*512 = 1873827, B = 1079324434, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1079324434 = 1 ∧ iter 119 9713919905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079324434 ↔ P 9713919905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 37, value 3042461. -/
theorem cell8_meet : iter 37 1079324434 = iter 37 9713919905 := by
  decide +kernel
/-- Cell 9 at j = 3659: u = 675 + 3659*1024 = 3747491, B = 2158554898, arrivals 112/101. -/
theorem cell9_arrivals :
    iter 112 2158554898 = 1 ∧ iter 101 19426994081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2158554898 ↔ P 19426994081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2158554898 ≠ iter k 19426994081 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3659: u = 163 + 3659*2048 = 7493795, B = 4316426002, arrivals 159/178. -/
theorem cell10_arrivals :
    iter 159 4316426002 = 1 ∧ iter 178 38847834017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4316426002 ↔ P 38847834017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4316426002 ≠ iter k 38847834017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3659: u = 1187 + 3659*4096 = 14988451, B = 8633347858, arrivals 160/420. -/
theorem cell11_arrivals :
    iter 160 8633347858 = 1 ∧ iter 420 77700130721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8633347858 ↔ P 77700130721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 419, value 2. -/
theorem cell11_meet : iter 419 8633347858 = iter 419 77700130721 := by
  decide +kernel
/-- Cell 12 at j = 3659: u = 7331 + 3659*8192 = 29981859, B = 17269550866, arrivals 169/183. -/
theorem cell12_arrivals :
    iter 169 17269550866 = 1 ∧ iter 183 155425957793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17269550866 ↔ P 155425957793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 17269550866 = iter 182 155425957793 := by
  decide +kernel
/-- Cell 13 at j = 3659: u = 3235 + 3659*16384 = 59952291, B = 34532519698, arrivals 184/105. -/
theorem cell13_arrivals :
    iter 184 34532519698 = 1 ∧ iter 105 310792677281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34532519698 ↔ P 310792677281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34532519698 ≠ iter k 310792677281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3659: u = 11427 + 3659*32768 = 119909539, B = 69067894546, arrivals 190/228. -/
theorem cell14_arrivals :
    iter 190 69067894546 = 1 ∧ iter 228 621611050913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69067894546 ↔ P 621611050913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 227, value 2. -/
theorem cell14_meet : iter 227 69067894546 = iter 227 621611050913 := by
  decide +kernel
/-- Cell 16 at j = 3659: u = 27811 + 3659*131072 = 479620259, B = 276261269266, arrivals 173/154. -/
theorem cell16_arrivals :
    iter 173 276261269266 = 1 ∧ iter 154 2486351423393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276261269266 ↔ P 2486351423393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276261269266 ≠ iter k 2486351423393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3659: u = 224419 + 3659*262144 = 959409315, B = 552619765522, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 552619765522 = 1 ∧ iter 188 4973577889697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552619765522 ↔ P 4973577889697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 59, value 197375987. -/
theorem cell17_meet : iter 59 552619765522 = iter 59 4973577889697 := by
  decide +kernel
/-- Cell 18 at j = 3659: u = 93347 + 3659*524288 = 1918463139, B = 1105034768146, arrivals 110/156. -/
theorem cell18_arrivals :
    iter 110 1105034768146 = 1 ∧ iter 156 9945312913313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105034768146 ↔ P 9945312913313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 1105034768146 = iter 155 9945312913313 := by
  decide +kernel
/-- Cell 28 at j = 3659: u = 409824419 + 3659*452984832 = 1657881324707, B = 954939643031314, arrivals 199/226. -/
theorem cell28_arrivals :
    iter 199 954939643031314 = 1 ∧ iter 226 8594456787281825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 954939643031314 ↔ P 8594456787281825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 954939643031314 ≠ iter k 8594456787281825 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3659: [2, 3, 5, 9, 10, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16864786 ≠ iter k 151783073 ∧
    iter k 33727762 ≠ iter k 303549857 ∧
    iter k 134887186 ≠ iter k 1213984673 ∧
    iter k 2158554898 ≠ iter k 19426994081 ∧
    iter k 4316426002 ≠ iter k 38847834017 ∧
    iter k 34532519698 ≠ iter k 310792677281 ∧
    iter k 276261269266 ≠ iter k 2486351423393 ∧
    iter k 954939643031314 ≠ iter k 8594456787281825 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3659
