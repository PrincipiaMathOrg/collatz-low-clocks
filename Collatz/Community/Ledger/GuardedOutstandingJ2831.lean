set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2831.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2831, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2831 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2831.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2831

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










/-- Cell 0 at j = 2831: u = 0 + 2831*2 = 5662, B = 3261394, arrivals 136/117. -/
theorem cell0_arrivals :
    iter 136 3261394 = 1 ∧ iter 117 29352545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3261394 ↔ P 29352545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3261394 ≠ iter k 29352545 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2831: u = 1 + 2831*4 = 11325, B = 6523282, arrivals 80/137. -/
theorem cell1_arrivals :
    iter 80 6523282 = 1 ∧ iter 137 58709537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6523282 ↔ P 58709537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6523282 ≠ iter k 58709537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2831: u = 7 + 2831*8 = 22655, B = 13049362, arrivals 138/122. -/
theorem cell2_arrivals :
    iter 138 13049362 = 1 ∧ iter 122 117444257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13049362 ↔ P 117444257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 13049362 = iter 137 117444257 := by
  decide +kernel
/-- Cell 3 at j = 2831: u = 11 + 2831*16 = 45307, B = 26096914, arrivals 196/158. -/
theorem cell3_arrivals :
    iter 196 26096914 = 1 ∧ iter 158 234872225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26096914 ↔ P 234872225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 195, value 2. -/
theorem cell3_meet : iter 195 26096914 = iter 195 234872225 := by
  decide +kernel
/-- Cell 4 at j = 2831: u = 19 + 2831*32 = 90611, B = 52192018, arrivals 140/102. -/
theorem cell4_arrivals :
    iter 140 52192018 = 1 ∧ iter 102 469728161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52192018 ↔ P 469728161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 52192018 = iter 139 469728161 := by
  decide +kernel
/-- Cell 5 at j = 2831: u = 3 + 2831*64 = 181187, B = 104363794, arrivals 122/103. -/
theorem cell5_arrivals :
    iter 122 104363794 = 1 ∧ iter 103 939274145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104363794 ↔ P 939274145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 104363794 ≠ iter k 939274145 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2831: u = 99 + 2831*128 = 362467, B = 208781074, arrivals 104/142. -/
theorem cell6_arrivals :
    iter 104 208781074 = 1 ∧ iter 142 1879029665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208781074 ↔ P 1879029665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 208781074 = iter 141 1879029665 := by
  decide +kernel
/-- Cell 7 at j = 2831: u = 35 + 2831*256 = 724771, B = 417468178, arrivals 162/162. -/
theorem cell7_arrivals :
    iter 162 417468178 = 1 ∧ iter 162 3757213601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417468178 ↔ P 3757213601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 94036403. -/
theorem cell7_meet : iter 18 417468178 = iter 18 3757213601 := by
  decide +kernel
/-- Cell 8 at j = 2831: u = 419 + 2831*512 = 1449891, B = 835137298, arrivals 125/144. -/
theorem cell8_arrivals :
    iter 125 835137298 = 1 ∧ iter 144 7516235681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835137298 ↔ P 7516235681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 835137298 ≠ iter k 7516235681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2831: u = 675 + 2831*1024 = 2899619, B = 1670180626, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1670180626 = 1 ∧ iter 129 15031625633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1670180626 ↔ P 15031625633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 74, value 119441. -/
theorem cell9_meet : iter 74 1670180626 = iter 74 15031625633 := by
  decide +kernel
/-- Cell 10 at j = 2831: u = 163 + 2831*2048 = 5798051, B = 3339677458, arrivals 127/173. -/
theorem cell10_arrivals :
    iter 127 3339677458 = 1 ∧ iter 173 30057097121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3339677458 ↔ P 30057097121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3339677458 = iter 172 30057097121 := by
  decide +kernel
/-- Cell 11 at j = 2831: u = 1187 + 2831*4096 = 11596963, B = 6679850770, arrivals 128/147. -/
theorem cell11_arrivals :
    iter 128 6679850770 = 1 ∧ iter 147 60118656929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6679850770 ↔ P 60118656929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6679850770 ≠ iter k 60118656929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2831: u = 7331 + 2831*8192 = 23198883, B = 13362556690, arrivals 132/143. -/
theorem cell12_arrivals :
    iter 132 13362556690 = 1 ∧ iter 143 120263010209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13362556690 ↔ P 120263010209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13362556690 ≠ iter k 120263010209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2831: u = 3235 + 2831*16384 = 46386339, B = 26718531346, arrivals 149/206. -/
theorem cell13_arrivals :
    iter 149 26718531346 = 1 ∧ iter 206 240466782113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26718531346 ↔ P 240466782113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26718531346 ≠ iter k 240466782113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2831: u = 11427 + 2831*32768 = 92777635, B = 53439917842, arrivals 150/131. -/
theorem cell14_arrivals :
    iter 150 53439917842 = 1 ∧ iter 131 480959260577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53439917842 ↔ P 480959260577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53439917842 ≠ iter k 480959260577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2831: u = 27811 + 2831*131072 = 371092643, B = 213749362450, arrivals 209/209. -/
theorem cell16_arrivals :
    iter 209 213749362450 = 1 ∧ iter 209 1923744262049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213749362450 ↔ P 1923744262049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 52, value 4468214. -/
theorem cell16_meet : iter 52 213749362450 = iter 52 1923744262049 := by
  decide +kernel
/-- Cell 17 at j = 2831: u = 224419 + 2831*262144 = 742354083, B = 427595951890, arrivals 148/148. -/
theorem cell17_arrivals :
    iter 148 427595951890 = 1 ∧ iter 148 3848363567009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427595951890 ↔ P 3848363567009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 119, value 81821. -/
theorem cell17_meet : iter 119 427595951890 = iter 119 3848363567009 := by
  decide +kernel
/-- Cell 18 at j = 2831: u = 93347 + 2831*524288 = 1484352675, B = 854987140882, arrivals 135/135. -/
theorem cell18_arrivals :
    iter 135 854987140882 = 1 ∧ iter 135 7694884267937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854987140882 ↔ P 7694884267937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 53617916. -/
theorem cell18_meet : iter 52 854987140882 = iter 52 7694884267937 := by
  decide +kernel
/-- Cell 28 at j = 2831: u = 409824419 + 2831*452984832 = 1282809883811, B = 738898493075218, arrivals 224/154. -/
theorem cell28_arrivals :
    iter 224 738898493075218 = 1 ∧ iter 154 6650086437676961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 738898493075218 ↔ P 6650086437676961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 223, value 2. -/
theorem cell28_meet : iter 223 738898493075218 = iter 223 6650086437676961 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2831: [0, 1, 5, 8, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3261394 ≠ iter k 29352545 ∧
    iter k 6523282 ≠ iter k 58709537 ∧
    iter k 104363794 ≠ iter k 939274145 ∧
    iter k 835137298 ≠ iter k 7516235681 ∧
    iter k 6679850770 ≠ iter k 60118656929 ∧
    iter k 13362556690 ≠ iter k 120263010209 ∧
    iter k 26718531346 ≠ iter k 240466782113 ∧
    iter k 53439917842 ≠ iter k 480959260577 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2831
