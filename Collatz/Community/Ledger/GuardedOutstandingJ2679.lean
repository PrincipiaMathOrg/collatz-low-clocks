set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2679.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2679, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2679 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2679.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2679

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










/-- Cell 0 at j = 2679: u = 0 + 2679*2 = 5358, B = 3086290, arrivals 166/93. -/
theorem cell0_arrivals :
    iter 166 3086290 = 1 ∧ iter 93 27776609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3086290 ↔ P 27776609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3086290 ≠ iter k 27776609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2679: u = 1 + 2679*4 = 10717, B = 6173074, arrivals 91/110. -/
theorem cell1_arrivals :
    iter 91 6173074 = 1 ∧ iter 110 55557665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6173074 ↔ P 55557665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6173074 ≠ iter k 55557665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2679: u = 7 + 2679*8 = 21439, B = 12348946, arrivals 92/95. -/
theorem cell2_arrivals :
    iter 92 12348946 = 1 ∧ iter 95 111140513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12348946 ↔ P 111140513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12348946 ≠ iter k 111140513 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2679: u = 11 + 2679*16 = 42875, B = 24696082, arrivals 93/150. -/
theorem cell3_arrivals :
    iter 93 24696082 = 1 ∧ iter 150 222264737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24696082 ↔ P 222264737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24696082 ≠ iter k 222264737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2679: u = 19 + 2679*32 = 85747, B = 49390354, arrivals 132/151. -/
theorem cell4_arrivals :
    iter 132 49390354 = 1 ∧ iter 151 444513185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49390354 ↔ P 444513185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49390354 ≠ iter k 444513185 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2679: u = 3 + 2679*64 = 171459, B = 98760466, arrivals 160/171. -/
theorem cell5_arrivals :
    iter 160 98760466 = 1 ∧ iter 171 888844193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98760466 ↔ P 888844193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98760466 ≠ iter k 888844193 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2679: u = 99 + 2679*128 = 343011, B = 197574418, arrivals 96/96. -/
theorem cell6_arrivals :
    iter 96 197574418 = 1 ∧ iter 96 1778169761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197574418 ↔ P 1778169761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 74, value 524. -/
theorem cell6_meet : iter 74 197574418 = iter 74 1778169761 := by
  decide +kernel
/-- Cell 7 at j = 2679: u = 35 + 2679*256 = 685859, B = 395054866, arrivals 100/100. -/
theorem cell7_arrivals :
    iter 100 395054866 = 1 ∧ iter 100 3555493793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 395054866 ↔ P 3555493793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 14078135. -/
theorem cell7_meet : iter 27 395054866 = iter 27 3555493793 := by
  decide +kernel
/-- Cell 8 at j = 2679: u = 419 + 2679*512 = 1372067, B = 790310674, arrivals 174/174. -/
theorem cell8_arrivals :
    iter 174 790310674 = 1 ∧ iter 174 7112796065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790310674 ↔ P 7112796065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 16689440. -/
theorem cell8_meet : iter 23 790310674 = iter 23 7112796065 := by
  decide +kernel
/-- Cell 9 at j = 2679: u = 675 + 2679*1024 = 2743971, B = 1580527378, arrivals 221/221. -/
theorem cell9_arrivals :
    iter 221 1580527378 = 1 ∧ iter 221 14224746401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1580527378 ↔ P 14224746401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 427706669. -/
theorem cell9_meet : iter 32 1580527378 = iter 32 14224746401 := by
  decide +kernel
/-- Cell 10 at j = 2679: u = 163 + 2679*2048 = 5486755, B = 3160370962, arrivals 176/146. -/
theorem cell10_arrivals :
    iter 176 3160370962 = 1 ∧ iter 146 28443338657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3160370962 ↔ P 28443338657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3160370962 = iter 175 28443338657 := by
  decide +kernel
/-- Cell 11 at j = 2679: u = 1187 + 2679*4096 = 10974371, B = 6321237778, arrivals 85/166. -/
theorem cell11_arrivals :
    iter 85 6321237778 = 1 ∧ iter 166 56891140001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6321237778 ↔ P 56891140001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6321237778 ≠ iter k 56891140001 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2679: u = 7331 + 2679*8192 = 21953699, B = 12645330706, arrivals 243/186. -/
theorem cell12_arrivals :
    iter 243 12645330706 = 1 ∧ iter 186 113807976353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12645330706 ↔ P 113807976353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12645330706 ≠ iter k 113807976353 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2679: u = 3235 + 2679*16384 = 43895971, B = 25284079378, arrivals 244/168. -/
theorem cell13_arrivals :
    iter 244 25284079378 = 1 ∧ iter 168 227556714401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25284079378 ↔ P 227556714401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 243, value 2. -/
theorem cell13_meet : iter 243 25284079378 = iter 243 227556714401 := by
  decide +kernel
/-- Cell 14 at j = 2679: u = 11427 + 2679*32768 = 87796899, B = 50571013906, arrivals 245/245. -/
theorem cell14_arrivals :
    iter 245 50571013906 = 1 ∧ iter 245 455139125153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50571013906 ↔ P 455139125153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 133, value 34877. -/
theorem cell14_meet : iter 133 50571013906 = iter 133 455139125153 := by
  decide +kernel
/-- Cell 16 at j = 2679: u = 27811 + 2679*131072 = 351169699, B = 202273746706, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 202273746706 = 1 ∧ iter 125 1820463720353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202273746706 ↔ P 1820463720353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 360817274. -/
theorem cell16_meet : iter 44 202273746706 = iter 44 1820463720353 := by
  decide +kernel
/-- Cell 17 at j = 2679: u = 224419 + 2679*262144 = 702508195, B = 404644720402, arrivals 183/164. -/
theorem cell17_arrivals :
    iter 183 404644720402 = 1 ∧ iter 164 3641802483617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404644720402 ↔ P 3641802483617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 404644720402 ≠ iter k 3641802483617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2679: u = 93347 + 2679*524288 = 1404660899, B = 809084677906, arrivals 173/211. -/
theorem cell18_arrivals :
    iter 173 809084677906 = 1 ∧ iter 211 7281762101153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 809084677906 ↔ P 7281762101153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 809084677906 = iter 210 7281762101153 := by
  decide +kernel
/-- Cell 28 at j = 2679: u = 409824419 + 2679*452984832 = 1213956189347, B = 699238765063954, arrivals 235/216. -/
theorem cell28_arrivals :
    iter 235 699238765063954 = 1 ∧ iter 216 6293148885575585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 699238765063954 ↔ P 6293148885575585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 699238765063954 ≠ iter k 6293148885575585 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2679: [0, 1, 2, 3, 4, 5, 11, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3086290 ≠ iter k 27776609 ∧
    iter k 6173074 ≠ iter k 55557665 ∧
    iter k 12348946 ≠ iter k 111140513 ∧
    iter k 24696082 ≠ iter k 222264737 ∧
    iter k 49390354 ≠ iter k 444513185 ∧
    iter k 98760466 ≠ iter k 888844193 ∧
    iter k 6321237778 ≠ iter k 56891140001 ∧
    iter k 12645330706 ≠ iter k 113807976353 ∧
    iter k 404644720402 ≠ iter k 3641802483617 ∧
    iter k 699238765063954 ≠ iter k 6293148885575585 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2679
