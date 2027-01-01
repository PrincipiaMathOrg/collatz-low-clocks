set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3201.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3201, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3201 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3201.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3201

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










/-- Cell 0 at j = 3201: u = 0 + 3201*2 = 6402, B = 3687634, arrivals 60/141. -/
theorem cell0_arrivals :
    iter 60 3687634 = 1 ∧ iter 141 33188705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3687634 ↔ P 33188705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3687634 ≠ iter k 33188705 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3201: u = 1 + 3201*4 = 12805, B = 7375762, arrivals 134/96. -/
theorem cell1_arrivals :
    iter 134 7375762 = 1 ∧ iter 96 66381857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7375762 ↔ P 66381857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7375762 = iter 133 66381857 := by
  decide +kernel
/-- Cell 2 at j = 3201: u = 7 + 3201*8 = 25615, B = 14754322, arrivals 135/135. -/
theorem cell2_arrivals :
    iter 135 14754322 = 1 ∧ iter 135 132788897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14754322 ↔ P 132788897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 20. -/
theorem cell2_meet : iter 129 14754322 = iter 129 132788897 := by
  decide +kernel
/-- Cell 3 at j = 3201: u = 11 + 3201*16 = 51227, B = 29506834, arrivals 128/136. -/
theorem cell3_arrivals :
    iter 128 29506834 = 1 ∧ iter 136 265561505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29506834 ↔ P 265561505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 29506834 = iter 135 265561505 := by
  decide +kernel
/-- Cell 4 at j = 3201: u = 19 + 3201*32 = 102451, B = 59011858, arrivals 91/99. -/
theorem cell4_arrivals :
    iter 91 59011858 = 1 ∧ iter 99 531106721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59011858 ↔ P 531106721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 59011858 = iter 98 531106721 := by
  decide +kernel
/-- Cell 5 at j = 3201: u = 3 + 3201*64 = 204867, B = 118003474, arrivals 138/119. -/
theorem cell5_arrivals :
    iter 138 118003474 = 1 ∧ iter 119 1062031265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118003474 ↔ P 1062031265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118003474 ≠ iter k 1062031265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3201: u = 99 + 3201*128 = 409827, B = 236060434, arrivals 177/177. -/
theorem cell6_arrivals :
    iter 177 236060434 = 1 ∧ iter 177 2124543905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236060434 ↔ P 2124543905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 42, value 561449. -/
theorem cell6_meet : iter 42 236060434 = iter 42 2124543905 := by
  decide +kernel
/-- Cell 7 at j = 3201: u = 35 + 3201*256 = 819491, B = 472026898, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 472026898 = 1 ∧ iter 140 4248242081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472026898 ↔ P 4248242081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 70883984. -/
theorem cell7_meet : iter 17 472026898 = iter 17 4248242081 := by
  decide +kernel
/-- Cell 8 at j = 3201: u = 419 + 3201*512 = 1639331, B = 944254738, arrivals 217/217. -/
theorem cell8_arrivals :
    iter 217 944254738 = 1 ∧ iter 217 8498292641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 944254738 ↔ P 8498292641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 35, value 95821823. -/
theorem cell8_meet : iter 35 944254738 = iter 35 8498292641 := by
  decide +kernel
/-- Cell 9 at j = 3201: u = 675 + 3201*1024 = 3278499, B = 1888415506, arrivals 104/134. -/
theorem cell9_arrivals :
    iter 104 1888415506 = 1 ∧ iter 134 16995739553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1888415506 ↔ P 16995739553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 1888415506 = iter 133 16995739553 := by
  decide +kernel
/-- Cell 10 at j = 3201: u = 163 + 3201*2048 = 6555811, B = 3776147218, arrivals 119/151. -/
theorem cell10_arrivals :
    iter 119 3776147218 = 1 ∧ iter 151 33985324961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3776147218 ↔ P 33985324961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3776147218 = iter 150 33985324961 := by
  decide +kernel
/-- Cell 11 at j = 3201: u = 1187 + 3201*4096 = 13112483, B = 7552790290, arrivals 120/136. -/
theorem cell11_arrivals :
    iter 120 7552790290 = 1 ∧ iter 136 67975112609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7552790290 ↔ P 67975112609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 135, value 2. -/
theorem cell11_meet : iter 135 7552790290 = iter 135 67975112609 := by
  decide +kernel
/-- Cell 12 at j = 3201: u = 7331 + 3201*8192 = 26229923, B = 15108435730, arrivals 145/221. -/
theorem cell12_arrivals :
    iter 145 15108435730 = 1 ∧ iter 221 135975921569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15108435730 ↔ P 135975921569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 220, value 2. -/
theorem cell12_meet : iter 220 15108435730 = iter 220 135975921569 := by
  decide +kernel
/-- Cell 13 at j = 3201: u = 3235 + 3201*16384 = 52448419, B = 30210289426, arrivals 108/122. -/
theorem cell13_arrivals :
    iter 108 30210289426 = 1 ∧ iter 122 271892604833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30210289426 ↔ P 271892604833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 121, value 2. -/
theorem cell13_meet : iter 121 30210289426 = iter 121 271892604833 := by
  decide +kernel
/-- Cell 14 at j = 3201: u = 11427 + 3201*32768 = 104901795, B = 60423434002, arrivals 193/155. -/
theorem cell14_arrivals :
    iter 193 60423434002 = 1 ∧ iter 155 543810906017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60423434002 ↔ P 543810906017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 60423434002 = iter 192 543810906017 := by
  decide +kernel
/-- Cell 16 at j = 3201: u = 27811 + 3201*131072 = 419589283, B = 241683427090, arrivals 141/168. -/
theorem cell16_arrivals :
    iter 141 241683427090 = 1 ∧ iter 168 2175150843809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241683427090 ↔ P 2175150843809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 241683427090 ≠ iter k 2175150843809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3201: u = 224419 + 3201*262144 = 839347363, B = 483464081170, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 483464081170 = 1 ∧ iter 158 4351176730529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483464081170 ↔ P 4351176730529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 66, value 36423857. -/
theorem cell17_meet : iter 66 483464081170 = iter 66 4351176730529 := by
  decide +kernel
/-- Cell 18 at j = 3201: u = 93347 + 3201*524288 = 1678339235, B = 966723399442, arrivals 143/170. -/
theorem cell18_arrivals :
    iter 143 966723399442 = 1 ∧ iter 170 8700510594977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966723399442 ↔ P 8700510594977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 966723399442 ≠ iter k 8700510594977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3201: u = 409824419 + 3201*452984832 = 1450414271651, B = 835438620471058, arrivals 278/156. -/
theorem cell28_arrivals :
    iter 278 835438620471058 = 1 ∧ iter 156 7518947584239521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835438620471058 ↔ P 7518947584239521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 277, value 2. -/
theorem cell28_meet : iter 277 835438620471058 = iter 277 7518947584239521 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3201: [0, 5, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3687634 ≠ iter k 33188705 ∧
    iter k 118003474 ≠ iter k 1062031265 ∧
    iter k 241683427090 ≠ iter k 2175150843809 ∧
    iter k 966723399442 ≠ iter k 8700510594977 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3201
