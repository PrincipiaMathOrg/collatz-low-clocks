set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 911.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 911, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 911 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 911.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ911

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










/-- Cell 0 at j = 911: u = 0 + 911*2 = 1822, B = 1049554, arrivals 174/193. -/
theorem cell0_arrivals :
    iter 174 1049554 = 1 ∧ iter 193 9445985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1049554 ↔ P 9445985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1049554 ≠ iter k 9445985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 911: u = 1 + 911*4 = 3645, B = 2099602, arrivals 156/156. -/
theorem cell1_arrivals :
    iter 156 2099602 = 1 ∧ iter 156 18896417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2099602 ↔ P 18896417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 14780. -/
theorem cell1_meet : iter 23 2099602 = iter 23 18896417 := by
  decide +kernel
/-- Cell 2 at j = 911: u = 7 + 911*8 = 7295, B = 4202002, arrivals 65/92. -/
theorem cell2_arrivals :
    iter 65 4202002 = 1 ∧ iter 92 37818017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4202002 ↔ P 37818017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4202002 ≠ iter k 37818017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 911: u = 11 + 911*16 = 14587, B = 8402194, arrivals 66/88. -/
theorem cell3_arrivals :
    iter 66 8402194 = 1 ∧ iter 88 75619745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8402194 ↔ P 75619745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 2. -/
theorem cell3_meet : iter 87 8402194 = iter 87 75619745 := by
  decide +kernel
/-- Cell 4 at j = 911: u = 19 + 911*32 = 29171, B = 16802578, arrivals 105/124. -/
theorem cell4_arrivals :
    iter 105 16802578 = 1 ∧ iter 124 151223201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16802578 ↔ P 151223201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 16802578 ≠ iter k 151223201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 911: u = 3 + 911*64 = 58307, B = 33584914, arrivals 95/152. -/
theorem cell5_arrivals :
    iter 95 33584914 = 1 ∧ iter 152 302264225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33584914 ↔ P 302264225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 33584914 ≠ iter k 302264225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 911: u = 99 + 911*128 = 116707, B = 67223314, arrivals 126/161. -/
theorem cell6_arrivals :
    iter 126 67223314 = 1 ∧ iter 161 605009825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67223314 ↔ P 605009825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 67223314 ≠ iter k 605009825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 911: u = 35 + 911*256 = 233251, B = 134352658, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 134352658 = 1 ∧ iter 124 1209173921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134352658 ↔ P 1209173921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 30263483. -/
theorem cell7_meet : iter 18 134352658 = iter 18 1209173921 := by
  decide +kernel
/-- Cell 8 at j = 911: u = 419 + 911*512 = 466851, B = 268906258, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 268906258 = 1 ∧ iter 155 2420156321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268906258 ↔ P 2420156321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 13644146. -/
theorem cell8_meet : iter 36 268906258 = iter 36 2420156321 := by
  decide +kernel
/-- Cell 9 at j = 911: u = 675 + 911*1024 = 933539, B = 537718546, arrivals 118/126. -/
theorem cell9_arrivals :
    iter 118 537718546 = 1 ∧ iter 126 4839466913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 537718546 ↔ P 4839466913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 537718546 = iter 125 4839466913 := by
  decide +kernel
/-- Cell 10 at j = 911: u = 163 + 911*2048 = 1865891, B = 1074753298, arrivals 184/184. -/
theorem cell10_arrivals :
    iter 184 1074753298 = 1 ∧ iter 184 9672779681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074753298 ↔ P 9672779681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 20. -/
theorem cell10_meet : iter 178 1074753298 = iter 178 9672779681 := by
  decide +kernel
/-- Cell 11 at j = 911: u = 1187 + 911*4096 = 3732643, B = 2150002450, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 2150002450 = 1 ∧ iter 158 19350022049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2150002450 ↔ P 19350022049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 2394290. -/
theorem cell11_meet : iter 32 2150002450 = iter 32 19350022049 := by
  decide +kernel
/-- Cell 12 at j = 911: u = 7331 + 911*8192 = 7470243, B = 4302860050, arrivals 102/159. -/
theorem cell12_arrivals :
    iter 102 4302860050 = 1 ∧ iter 159 38725740449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4302860050 ↔ P 38725740449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4302860050 ≠ iter k 38725740449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 911: u = 3235 + 911*16384 = 14929059, B = 8599138066, arrivals 187/187. -/
theorem cell13_arrivals :
    iter 187 8599138066 = 1 ∧ iter 187 77392242593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8599138066 ↔ P 77392242593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 2157077. -/
theorem cell13_meet : iter 50 8599138066 = iter 50 77392242593 := by
  decide +kernel
/-- Cell 14 at j = 911: u = 11427 + 911*32768 = 29863075, B = 17201131282, arrivals 183/183. -/
theorem cell14_arrivals :
    iter 183 17201131282 = 1 ∧ iter 183 154810181537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17201131282 ↔ P 154810181537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 9091406. -/
theorem cell14_meet : iter 41 17201131282 = iter 41 154810181537 := by
  decide +kernel
/-- Cell 16 at j = 911: u = 27811 + 911*131072 = 119434403, B = 68794216210, arrivals 117/385. -/
theorem cell16_arrivals :
    iter 117 68794216210 = 1 ∧ iter 385 619147945889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68794216210 ↔ P 619147945889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 384, value 2. -/
theorem cell16_meet : iter 384 68794216210 = iter 384 619147945889 := by
  decide +kernel
/-- Cell 17 at j = 911: u = 224419 + 911*262144 = 239037603, B = 137685659410, arrivals 164/186. -/
theorem cell17_arrivals :
    iter 164 137685659410 = 1 ∧ iter 186 1239170934689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137685659410 ↔ P 1239170934689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 137685659410 = iter 185 1239170934689 := by
  decide +kernel
/-- Cell 18 at j = 911: u = 93347 + 911*524288 = 477719715, B = 275166555922, arrivals 211/211. -/
theorem cell18_arrivals :
    iter 211 275166555922 = 1 ∧ iter 211 2476499003297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275166555922 ↔ P 2476499003297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 98, value 23087. -/
theorem cell18_meet : iter 98 275166555922 = iter 98 2476499003297 := by
  decide +kernel
/-- Cell 28 at j = 911: u = 409824419 + 911*452984832 = 413079006371, B = 237933507669778, arrivals 235/208. -/
theorem cell28_arrivals :
    iter 235 237933507669778 = 1 ∧ iter 208 2141401569028001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237933507669778 ↔ P 2141401569028001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 237933507669778 ≠ iter k 2141401569028001 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 911: [0, 2, 4, 5, 6, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1049554 ≠ iter k 9445985 ∧
    iter k 4202002 ≠ iter k 37818017 ∧
    iter k 16802578 ≠ iter k 151223201 ∧
    iter k 33584914 ≠ iter k 302264225 ∧
    iter k 67223314 ≠ iter k 605009825 ∧
    iter k 4302860050 ≠ iter k 38725740449 ∧
    iter k 237933507669778 ≠ iter k 2141401569028001 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ911
