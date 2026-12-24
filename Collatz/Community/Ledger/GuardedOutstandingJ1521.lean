set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1521.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1521, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1521 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1521.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1521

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










/-- Cell 0 at j = 1521: u = 0 + 1521*2 = 3042, B = 1752274, arrivals 151/100. -/
theorem cell0_arrivals :
    iter 151 1752274 = 1 ∧ iter 100 15770465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1752274 ↔ P 15770465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1752274 ≠ iter k 15770465 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1521: u = 1 + 1521*4 = 6085, B = 3505042, arrivals 98/87. -/
theorem cell1_arrivals :
    iter 98 3505042 = 1 ∧ iter 87 31545377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3505042 ↔ P 31545377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3505042 ≠ iter k 31545377 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1521: u = 7 + 1521*8 = 12175, B = 7012882, arrivals 102/102. -/
theorem cell2_arrivals :
    iter 102 7012882 = 1 ∧ iter 102 63115937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7012882 ↔ P 63115937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 84, value 1073. -/
theorem cell2_meet : iter 84 7012882 = iter 84 63115937 := by
  decide +kernel
/-- Cell 3 at j = 1521: u = 11 + 1521*16 = 24347, B = 14023954, arrivals 146/119. -/
theorem cell3_arrivals :
    iter 146 14023954 = 1 ∧ iter 119 126215585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14023954 ↔ P 126215585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14023954 ≠ iter k 126215585 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1521: u = 19 + 1521*32 = 48691, B = 28046098, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 28046098 = 1 ∧ iter 120 252414881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28046098 ↔ P 252414881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 75, value 335. -/
theorem cell4_meet : iter 75 28046098 = iter 75 252414881 := by
  decide +kernel
/-- Cell 5 at j = 1521: u = 3 + 1521*64 = 97347, B = 56071954, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 56071954 = 1 ∧ iter 105 504647585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56071954 ↔ P 504647585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 52, value 94943. -/
theorem cell5_meet : iter 52 56071954 = iter 52 504647585 := by
  decide +kernel
/-- Cell 6 at j = 1521: u = 99 + 1521*128 = 194787, B = 112197394, arrivals 149/106. -/
theorem cell6_arrivals :
    iter 149 112197394 = 1 ∧ iter 106 1009776545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112197394 ↔ P 1009776545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 112197394 ≠ iter k 1009776545 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1521: u = 35 + 1521*256 = 389411, B = 224300818, arrivals 150/150. -/
theorem cell7_arrivals :
    iter 150 224300818 = 1 ∧ iter 150 2018707361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224300818 ↔ P 2018707361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 33683114. -/
theorem cell7_meet : iter 17 224300818 = iter 17 2018707361 := by
  decide +kernel
/-- Cell 8 at j = 1521: u = 419 + 1521*512 = 779171, B = 448802578, arrivals 124/124. -/
theorem cell8_arrivals :
    iter 124 448802578 = 1 ∧ iter 124 4039223201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448802578 ↔ P 4039223201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 37910477. -/
theorem cell8_meet : iter 21 448802578 = iter 21 4039223201 := by
  decide +kernel
/-- Cell 9 at j = 1521: u = 675 + 1521*1024 = 1558179, B = 897511186, arrivals 125/125. -/
theorem cell9_arrivals :
    iter 125 897511186 = 1 ∧ iter 125 8077600673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897511186 ↔ P 8077600673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 37906508. -/
theorem cell9_meet : iter 22 897511186 = iter 22 8077600673 := by
  decide +kernel
/-- Cell 10 at j = 1521: u = 163 + 1521*2048 = 3115171, B = 1794338578, arrivals 110/180. -/
theorem cell10_arrivals :
    iter 110 1794338578 = 1 ∧ iter 180 16149047201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1794338578 ↔ P 16149047201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 179, value 2. -/
theorem cell10_meet : iter 179 1794338578 = iter 179 16149047201 := by
  decide +kernel
/-- Cell 11 at j = 1521: u = 1187 + 1521*4096 = 6231203, B = 3589173010, arrivals 181/127. -/
theorem cell11_arrivals :
    iter 181 3589173010 = 1 ∧ iter 127 32302557089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3589173010 ↔ P 32302557089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3589173010 = iter 180 32302557089 := by
  decide +kernel
/-- Cell 12 at j = 1521: u = 7331 + 1521*8192 = 12467363, B = 7181201170, arrivals 128/201. -/
theorem cell12_arrivals :
    iter 128 7181201170 = 1 ∧ iter 201 64630810529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7181201170 ↔ P 64630810529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7181201170 ≠ iter k 64630810529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1521: u = 3235 + 1521*16384 = 24923299, B = 14355820306, arrivals 175/175. -/
theorem cell13_arrivals :
    iter 175 14355820306 = 1 ∧ iter 175 129202382753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14355820306 ↔ P 129202382753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 80, value 1299341. -/
theorem cell13_meet : iter 80 14355820306 = iter 80 129202382753 := by
  decide +kernel
/-- Cell 14 at j = 1521: u = 11427 + 1521*32768 = 49851555, B = 28714495762, arrivals 184/130. -/
theorem cell14_arrivals :
    iter 184 28714495762 = 1 ∧ iter 130 258430461857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28714495762 ↔ P 258430461857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 28714495762 = iter 183 258430461857 := by
  decide +kernel
/-- Cell 16 at j = 1521: u = 27811 + 1521*131072 = 199388323, B = 114847674130, arrivals 159/116. -/
theorem cell16_arrivals :
    iter 159 114847674130 = 1 ∧ iter 116 1033629067169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114847674130 ↔ P 1033629067169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 114847674130 ≠ iter k 1033629067169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1521: u = 224419 + 1521*262144 = 398945443, B = 229792575250, arrivals 206/149. -/
theorem cell17_arrivals :
    iter 206 229792575250 = 1 ∧ iter 149 2068133177249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229792575250 ↔ P 2068133177249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 229792575250 ≠ iter k 2068133177249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1521: u = 93347 + 1521*524288 = 797535395, B = 459380387602, arrivals 161/245. -/
theorem cell18_arrivals :
    iter 161 459380387602 = 1 ∧ iter 245 4134423488417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459380387602 ↔ P 4134423488417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 244, value 2. -/
theorem cell18_meet : iter 244 459380387602 = iter 244 4134423488417 := by
  decide +kernel
/-- Cell 28 at j = 1521: u = 409824419 + 1521*452984832 = 689399753891, B = 397094258241298, arrivals 174/212. -/
theorem cell28_arrivals :
    iter 174 397094258241298 = 1 ∧ iter 212 3573848324171681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397094258241298 ↔ P 3573848324171681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 211, value 2. -/
theorem cell28_meet : iter 211 397094258241298 = iter 211 3573848324171681 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1521: [0, 1, 3, 6, 12, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1752274 ≠ iter k 15770465 ∧
    iter k 3505042 ≠ iter k 31545377 ∧
    iter k 14023954 ≠ iter k 126215585 ∧
    iter k 112197394 ≠ iter k 1009776545 ∧
    iter k 7181201170 ≠ iter k 64630810529 ∧
    iter k 114847674130 ≠ iter k 1033629067169 ∧
    iter k 229792575250 ≠ iter k 2068133177249 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1521
