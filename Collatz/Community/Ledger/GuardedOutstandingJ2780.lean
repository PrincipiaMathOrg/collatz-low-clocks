set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2780.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2780, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2780 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2780.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2780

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










/-- Cell 0 at j = 2780: u = 0 + 2780*2 = 5560, B = 3202642, arrivals 155/136. -/
theorem cell0_arrivals :
    iter 155 3202642 = 1 ∧ iter 136 28823777 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3202642 ↔ P 28823777 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3202642 ≠ iter k 28823777 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2780: u = 1 + 2780*4 = 11121, B = 6405778, arrivals 102/175. -/
theorem cell1_arrivals :
    iter 102 6405778 = 1 ∧ iter 175 57652001 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6405778 ↔ P 57652001 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6405778 ≠ iter k 57652001 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2780: u = 7 + 2780*8 = 22247, B = 12814354, arrivals 68/84. -/
theorem cell2_arrivals :
    iter 68 12814354 = 1 ∧ iter 84 115329185 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12814354 ↔ P 115329185 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 83, value 2. -/
theorem cell2_meet : iter 83 12814354 = iter 83 115329185 := by
  decide +kernel
/-- Cell 3 at j = 2780: u = 11 + 2780*16 = 44491, B = 25626898, arrivals 101/139. -/
theorem cell3_arrivals :
    iter 101 25626898 = 1 ∧ iter 139 230642081 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25626898 ↔ P 230642081 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 25626898 = iter 138 230642081 := by
  decide +kernel
/-- Cell 4 at j = 2780: u = 19 + 2780*32 = 88979, B = 51251986, arrivals 159/86. -/
theorem cell4_arrivals :
    iter 159 51251986 = 1 ∧ iter 86 461267873 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51251986 ↔ P 461267873 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51251986 ≠ iter k 461267873 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2780: u = 3 + 2780*64 = 177923, B = 102483730, arrivals 122/263. -/
theorem cell5_arrivals :
    iter 122 102483730 = 1 ∧ iter 263 922353569 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102483730 ↔ P 922353569 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102483730 ≠ iter k 922353569 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2780: u = 99 + 2780*128 = 355939, B = 205020946, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 205020946 = 1 ∧ iter 161 1845188513 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205020946 ↔ P 1845188513 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 73, value 3260. -/
theorem cell6_meet : iter 73 205020946 = iter 73 1845188513 := by
  decide +kernel
/-- Cell 7 at j = 2780: u = 35 + 2780*256 = 711715, B = 409947922, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 409947922 = 1 ∧ iter 73 3689531297 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409947922 ↔ P 3689531297 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41041082. -/
theorem cell7_meet : iter 16 409947922 = iter 16 3689531297 := by
  decide +kernel
/-- Cell 8 at j = 2780: u = 419 + 2780*512 = 1423779, B = 820096786, arrivals 144/163. -/
theorem cell8_arrivals :
    iter 144 820096786 = 1 ∧ iter 163 7380871073 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820096786 ↔ P 7380871073 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 820096786 ≠ iter k 7380871073 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2780: u = 675 + 2780*1024 = 2847395, B = 1640099602, arrivals 183/145. -/
theorem cell9_arrivals :
    iter 183 1640099602 = 1 ∧ iter 145 14760896417 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1640099602 ↔ P 14760896417 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 1640099602 = iter 182 14760896417 := by
  decide +kernel
/-- Cell 10 at j = 2780: u = 163 + 2780*2048 = 5693603, B = 3279515410, arrivals 165/160. -/
theorem cell10_arrivals :
    iter 165 3279515410 = 1 ∧ iter 160 29515638689 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3279515410 ↔ P 29515638689 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3279515410 ≠ iter k 29515638689 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2780: u = 1187 + 2780*4096 = 11388067, B = 6559526674, arrivals 250/250. -/
theorem cell11_arrivals :
    iter 250 6559526674 = 1 ∧ iter 250 59035740065 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6559526674 ↔ P 59035740065 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 842466845. -/
theorem cell11_meet : iter 41 6559526674 = iter 41 59035740065 := by
  decide +kernel
/-- Cell 12 at j = 2780: u = 7331 + 2780*8192 = 22781091, B = 13121908498, arrivals 78/162. -/
theorem cell12_arrivals :
    iter 78 13121908498 = 1 ∧ iter 162 118097176481 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13121908498 ↔ P 118097176481 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 161, value 2. -/
theorem cell12_meet : iter 161 13121908498 = iter 161 118097176481 := by
  decide +kernel
/-- Cell 13 at j = 2780: u = 3235 + 2780*16384 = 45550755, B = 26237234962, arrivals 163/179. -/
theorem cell13_arrivals :
    iter 163 26237234962 = 1 ∧ iter 179 236135114657 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26237234962 ↔ P 236135114657 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 26237234962 = iter 178 236135114657 := by
  decide +kernel
/-- Cell 14 at j = 2780: u = 11427 + 2780*32768 = 91106467, B = 52477325074, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 52477325074 = 1 ∧ iter 131 472295925665 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52477325074 ↔ P 472295925665 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 27736121. -/
theorem cell14_meet : iter 41 52477325074 = iter 41 472295925665 := by
  decide +kernel
/-- Cell 16 at j = 2780: u = 27811 + 2780*131072 = 364407971, B = 209898991378, arrivals 166/152. -/
theorem cell16_arrivals :
    iter 166 209898991378 = 1 ∧ iter 152 1889090922401 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209898991378 ↔ P 1889090922401 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 165, value 2. -/
theorem cell16_meet : iter 165 209898991378 = iter 165 1889090922401 := by
  decide +kernel
/-- Cell 17 at j = 2780: u = 224419 + 2780*262144 = 728984739, B = 419895209746, arrivals 153/153. -/
theorem cell17_arrivals :
    iter 153 419895209746 = 1 ∧ iter 153 3779056887713 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419895209746 ↔ P 3779056887713 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 30028178. -/
theorem cell17_meet : iter 74 419895209746 = iter 74 3779056887713 := by
  decide +kernel
/-- Cell 18 at j = 2780: u = 93347 + 2780*524288 = 1457613987, B = 839585656594, arrivals 154/184. -/
theorem cell18_arrivals :
    iter 154 839585656594 = 1 ∧ iter 184 7556270909345 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 839585656594 ↔ P 7556270909345 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 839585656594 = iter 183 7556270909345 := by
  decide +kernel
/-- Cell 28 at j = 2780: u = 409824419 + 2780*452984832 = 1259707657379, B = 725591610650386, arrivals 300/159. -/
theorem cell28_arrivals :
    iter 300 725591610650386 = 1 ∧ iter 159 6530324495853473 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725591610650386 ↔ P 6530324495853473 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 725591610650386 ≠ iter k 6530324495853473 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2780: [0, 1, 4, 5, 8, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3202642 ≠ iter k 28823777 ∧
    iter k 6405778 ≠ iter k 57652001 ∧
    iter k 51251986 ≠ iter k 461267873 ∧
    iter k 102483730 ≠ iter k 922353569 ∧
    iter k 820096786 ≠ iter k 7380871073 ∧
    iter k 3279515410 ≠ iter k 29515638689 ∧
    iter k 725591610650386 ≠ iter k 6530324495853473 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2780
