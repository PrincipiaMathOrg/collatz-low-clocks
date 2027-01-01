set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4165.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4165, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4165 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4165.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4165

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










/-- Cell 0 at j = 4165: u = 0 + 4165*2 = 8330, B = 4798162, arrivals 97/97. -/
theorem cell0_arrivals :
    iter 97 4798162 = 1 ∧ iter 97 43183457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4798162 ↔ P 43183457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 60, value 7715. -/
theorem cell0_meet : iter 60 4798162 = iter 60 43183457 := by
  decide +kernel
/-- Cell 1 at j = 4165: u = 1 + 4165*4 = 16661, B = 9596818, arrivals 98/101. -/
theorem cell1_arrivals :
    iter 98 9596818 = 1 ∧ iter 101 86371361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9596818 ↔ P 86371361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9596818 ≠ iter k 86371361 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4165: u = 7 + 4165*8 = 33327, B = 19196434, arrivals 151/240. -/
theorem cell2_arrivals :
    iter 151 19196434 = 1 ∧ iter 240 172767905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19196434 ↔ P 172767905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 19196434 ≠ iter k 172767905 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 4165: u = 11 + 4165*16 = 66651, B = 38391058, arrivals 168/119. -/
theorem cell3_arrivals :
    iter 168 38391058 = 1 ∧ iter 119 345519521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38391058 ↔ P 345519521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38391058 ≠ iter k 345519521 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4165: u = 19 + 4165*32 = 133299, B = 76780306, arrivals 101/150. -/
theorem cell4_arrivals :
    iter 101 76780306 = 1 ∧ iter 150 691022753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76780306 ↔ P 691022753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 76780306 ≠ iter k 691022753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4165: u = 3 + 4165*64 = 266563, B = 153540370, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 153540370 = 1 ∧ iter 151 1381863329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153540370 ↔ P 1381863329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 13898. -/
theorem cell5_meet : iter 80 153540370 = iter 80 1381863329 := by
  decide +kernel
/-- Cell 6 at j = 4165: u = 99 + 4165*128 = 533219, B = 307134226, arrivals 122/152. -/
theorem cell6_arrivals :
    iter 122 307134226 = 1 ∧ iter 152 2764208033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307134226 ↔ P 2764208033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 307134226 = iter 151 2764208033 := by
  decide +kernel
/-- Cell 7 at j = 4165: u = 35 + 4165*256 = 1066275, B = 614174482, arrivals 210/123. -/
theorem cell7_arrivals :
    iter 210 614174482 = 1 ∧ iter 123 5527570337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614174482 ↔ P 5527570337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 614174482 ≠ iter k 5527570337 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4165: u = 419 + 4165*512 = 2132899, B = 1228549906, arrivals 157/105. -/
theorem cell8_arrivals :
    iter 157 1228549906 = 1 ∧ iter 105 11056949153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228549906 ↔ P 11056949153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 156, value 2. -/
theorem cell8_meet : iter 156 1228549906 = iter 156 11056949153 := by
  decide +kernel
/-- Cell 9 at j = 4165: u = 675 + 4165*1024 = 4265635, B = 2457005842, arrivals 125/147. -/
theorem cell9_arrivals :
    iter 125 2457005842 = 1 ∧ iter 147 22113052577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2457005842 ↔ P 22113052577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 146, value 2. -/
theorem cell9_meet : iter 146 2457005842 = iter 146 22113052577 := by
  decide +kernel
/-- Cell 10 at j = 4165: u = 163 + 4165*2048 = 8530083, B = 4913327890, arrivals 175/275. -/
theorem cell10_arrivals :
    iter 175 4913327890 = 1 ∧ iter 275 44219951009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4913327890 ↔ P 44219951009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 274, value 2. -/
theorem cell10_meet : iter 274 4913327890 = iter 274 44219951009 := by
  decide +kernel
/-- Cell 11 at j = 4165: u = 1187 + 4165*4096 = 17061027, B = 9827151634, arrivals 111/149. -/
theorem cell11_arrivals :
    iter 111 9827151634 = 1 ∧ iter 149 88444364705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9827151634 ↔ P 88444364705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 9827151634 = iter 148 88444364705 := by
  decide +kernel
/-- Cell 12 at j = 4165: u = 7331 + 4165*8192 = 34127011, B = 19657158418, arrivals 150/250. -/
theorem cell12_arrivals :
    iter 150 19657158418 = 1 ∧ iter 250 176914425761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19657158418 ↔ P 176914425761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 249, value 2. -/
theorem cell12_meet : iter 249 19657158418 = iter 249 176914425761 := by
  decide +kernel
/-- Cell 13 at j = 4165: u = 3235 + 4165*16384 = 68242595, B = 39307734802, arrivals 194/178. -/
theorem cell13_arrivals :
    iter 194 39307734802 = 1 ∧ iter 178 353769613217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39307734802 ↔ P 353769613217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 193, value 2. -/
theorem cell13_meet : iter 193 39307734802 = iter 193 353769613217 := by
  decide +kernel
/-- Cell 14 at j = 4165: u = 11427 + 4165*32768 = 136490147, B = 78618324754, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 78618324754 = 1 ∧ iter 114 707564922785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78618324754 ↔ P 707564922785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 88, value 3089. -/
theorem cell14_meet : iter 88 78618324754 = iter 88 707564922785 := by
  decide +kernel
/-- Cell 16 at j = 4165: u = 27811 + 4165*131072 = 545942691, B = 314462990098, arrivals 181/116. -/
theorem cell16_arrivals :
    iter 181 314462990098 = 1 ∧ iter 116 2830166910881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314462990098 ↔ P 2830166910881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 314462990098 ≠ iter k 2830166910881 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 4165: u = 224419 + 4165*262144 = 1092054179, B = 629023207186, arrivals 155/461. -/
theorem cell17_arrivals :
    iter 155 629023207186 = 1 ∧ iter 461 5661208864673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 629023207186 ↔ P 5661208864673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 460, value 2. -/
theorem cell17_meet : iter 460 629023207186 = iter 460 5661208864673 := by
  decide +kernel
/-- Cell 18 at j = 4165: u = 93347 + 4165*524288 = 2183752867, B = 1257841651474, arrivals 164/218. -/
theorem cell18_arrivals :
    iter 164 1257841651474 = 1 ∧ iter 218 11320574863265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1257841651474 ↔ P 11320574863265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 217, value 2. -/
theorem cell18_meet : iter 217 1257841651474 = iter 217 11320574863265 := by
  decide +kernel
/-- Cell 28 at j = 4165: u = 409824419 + 4165*452984832 = 1887091649699, B = 1086964790226706, arrivals 280/161. -/
theorem cell28_arrivals :
    iter 280 1086964790226706 = 1 ∧ iter 161 9782683112040353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1086964790226706 ↔ P 9782683112040353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1086964790226706 ≠ iter k 9782683112040353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 4165: [1, 2, 3, 4, 7, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9596818 ≠ iter k 86371361 ∧
    iter k 19196434 ≠ iter k 172767905 ∧
    iter k 38391058 ≠ iter k 345519521 ∧
    iter k 76780306 ≠ iter k 691022753 ∧
    iter k 614174482 ≠ iter k 5527570337 ∧
    iter k 314462990098 ≠ iter k 2830166910881 ∧
    iter k 1086964790226706 ≠ iter k 9782683112040353 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ4165
