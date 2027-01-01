set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 803.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 803, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 803 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 803.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ803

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










/-- Cell 0 at j = 803: u = 0 + 803*2 = 1606, B = 925138, arrivals 58/93. -/
theorem cell0_arrivals :
    iter 58 925138 = 1 ∧ iter 93 8326241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 925138 ↔ P 8326241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 925138 ≠ iter k 8326241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 803: u = 1 + 803*4 = 3213, B = 1850770, arrivals 132/113. -/
theorem cell1_arrivals :
    iter 132 1850770 = 1 ∧ iter 113 16656929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1850770 ↔ P 16656929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1850770 ≠ iter k 16656929 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 803: u = 7 + 803*8 = 6431, B = 3704338, arrivals 209/60. -/
theorem cell2_arrivals :
    iter 209 3704338 = 1 ∧ iter 60 33339041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3704338 ↔ P 33339041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3704338 ≠ iter k 33339041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 803: u = 11 + 803*16 = 12859, B = 7406866, arrivals 96/126. -/
theorem cell3_arrivals :
    iter 96 7406866 = 1 ∧ iter 126 66661793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7406866 ↔ P 66661793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 7406866 = iter 125 66661793 := by
  decide +kernel
/-- Cell 4 at j = 803: u = 19 + 803*32 = 25715, B = 14811922, arrivals 127/97. -/
theorem cell4_arrivals :
    iter 127 14811922 = 1 ∧ iter 97 133307297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14811922 ↔ P 133307297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 14811922 = iter 126 133307297 := by
  decide +kernel
/-- Cell 5 at j = 803: u = 3 + 803*64 = 51395, B = 29603602, arrivals 98/182. -/
theorem cell5_arrivals :
    iter 98 29603602 = 1 ∧ iter 182 266432417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29603602 ↔ P 266432417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 29603602 = iter 181 266432417 := by
  decide +kernel
/-- Cell 6 at j = 803: u = 99 + 803*128 = 102883, B = 59260690, arrivals 80/99. -/
theorem cell6_arrivals :
    iter 80 59260690 = 1 ∧ iter 99 533346209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59260690 ↔ P 533346209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 59260690 ≠ iter k 533346209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 803: u = 35 + 803*256 = 205603, B = 118427410, arrivals 100/138. -/
theorem cell7_arrivals :
    iter 100 118427410 = 1 ∧ iter 138 1065846689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118427410 ↔ P 1065846689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 137, value 2. -/
theorem cell7_meet : iter 137 118427410 = iter 137 1065846689 := by
  decide +kernel
/-- Cell 8 at j = 803: u = 419 + 803*512 = 411555, B = 237055762, arrivals 101/131. -/
theorem cell8_arrivals :
    iter 101 237055762 = 1 ∧ iter 131 2133501857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237055762 ↔ P 2133501857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 237055762 = iter 130 2133501857 := by
  decide +kernel
/-- Cell 9 at j = 803: u = 675 + 803*1024 = 822947, B = 474017554, arrivals 132/213. -/
theorem cell9_arrivals :
    iter 132 474017554 = 1 ∧ iter 213 4266157985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474017554 ↔ P 4266157985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 474017554 ≠ iter k 4266157985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 803: u = 163 + 803*2048 = 1644707, B = 947351314, arrivals 206/187. -/
theorem cell10_arrivals :
    iter 206 947351314 = 1 ∧ iter 187 8526161825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947351314 ↔ P 8526161825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 947351314 ≠ iter k 8526161825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 803: u = 1187 + 803*4096 = 3290275, B = 1895198482, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 1895198482 = 1 ∧ iter 180 17056786337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1895198482 ↔ P 17056786337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 44, value 30426011. -/
theorem cell11_meet : iter 44 1895198482 = iter 44 17056786337 := by
  decide +kernel
/-- Cell 12 at j = 803: u = 7331 + 803*8192 = 6585507, B = 3793252114, arrivals 116/162. -/
theorem cell12_arrivals :
    iter 116 3793252114 = 1 ∧ iter 162 34139269025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3793252114 ↔ P 34139269025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 3793252114 = iter 161 34139269025 := by
  decide +kernel
/-- Cell 13 at j = 803: u = 3235 + 803*16384 = 13159587, B = 7579922194, arrivals 120/136. -/
theorem cell13_arrivals :
    iter 120 7579922194 = 1 ∧ iter 136 68219299745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7579922194 ↔ P 68219299745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 135, value 2. -/
theorem cell13_meet : iter 135 7579922194 = iter 135 68219299745 := by
  decide +kernel
/-- Cell 14 at j = 803: u = 11427 + 803*32768 = 26324131, B = 15162699538, arrivals 229/121. -/
theorem cell14_arrivals :
    iter 229 15162699538 = 1 ∧ iter 121 136464295841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15162699538 ↔ P 136464295841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 15162699538 = iter 228 136464295841 := by
  decide +kernel
/-- Cell 16 at j = 803: u = 27811 + 803*131072 = 105278627, B = 60640489234, arrivals 139/139. -/
theorem cell16_arrivals :
    iter 139 60640489234 = 1 ∧ iter 139 545764403105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60640489234 ↔ P 545764403105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 180081515. -/
theorem cell16_meet : iter 29 60640489234 = iter 29 545764403105 := by
  decide +kernel
/-- Cell 17 at j = 803: u = 224419 + 803*262144 = 210726051, B = 121378205458, arrivals 110/124. -/
theorem cell17_arrivals :
    iter 110 121378205458 = 1 ∧ iter 124 1092403849121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121378205458 ↔ P 1092403849121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 123, value 2. -/
theorem cell17_meet : iter 123 121378205458 = iter 123 1092403849121 := by
  decide +kernel
/-- Cell 18 at j = 803: u = 93347 + 803*524288 = 421096611, B = 242551648018, arrivals 149/176. -/
theorem cell18_arrivals :
    iter 149 242551648018 = 1 ∧ iter 176 2182964832161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242551648018 ↔ P 2182964832161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 242551648018 ≠ iter k 2182964832161 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 803: u = 409824419 + 803*452984832 = 364156644515, B = 209754227240722, arrivals 200/130. -/
theorem cell28_arrivals :
    iter 200 209754227240722 = 1 ∧ iter 130 1887788045166497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209754227240722 ↔ P 1887788045166497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 199, value 2. -/
theorem cell28_meet : iter 199 209754227240722 = iter 199 1887788045166497 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 803: [0, 1, 2, 6, 9, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 925138 ≠ iter k 8326241 ∧
    iter k 1850770 ≠ iter k 16656929 ∧
    iter k 3704338 ≠ iter k 33339041 ∧
    iter k 59260690 ≠ iter k 533346209 ∧
    iter k 474017554 ≠ iter k 4266157985 ∧
    iter k 947351314 ≠ iter k 8526161825 ∧
    iter k 242551648018 ≠ iter k 2182964832161 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ803
