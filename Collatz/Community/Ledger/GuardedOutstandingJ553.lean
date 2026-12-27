set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 553.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 553, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 553 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 553.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ553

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










/-- Cell 0 at j = 553: u = 0 + 553*2 = 1106, B = 637138, arrivals 121/121. -/
theorem cell0_arrivals :
    iter 121 637138 = 1 ∧ iter 121 5734241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637138 ↔ P 5734241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 94, value 209. -/
theorem cell0_meet : iter 94 637138 = iter 94 5734241 := by
  decide +kernel
/-- Cell 1 at j = 553: u = 1 + 553*4 = 2213, B = 1274770, arrivals 122/122. -/
theorem cell1_arrivals :
    iter 122 1274770 = 1 ∧ iter 122 11472929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1274770 ↔ P 11472929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 95, value 209. -/
theorem cell1_meet : iter 95 1274770 = iter 95 11472929 := by
  decide +kernel
/-- Cell 2 at j = 553: u = 7 + 553*8 = 4431, B = 2552338, arrivals 142/161. -/
theorem cell2_arrivals :
    iter 142 2552338 = 1 ∧ iter 161 22971041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2552338 ↔ P 22971041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2552338 ≠ iter k 22971041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 553: u = 11 + 553*16 = 8859, B = 5102866, arrivals 162/162. -/
theorem cell3_arrivals :
    iter 162 5102866 = 1 ∧ iter 162 45925793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5102866 ↔ P 45925793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 50, value 11522. -/
theorem cell3_meet : iter 50 5102866 = iter 50 45925793 := by
  decide +kernel
/-- Cell 4 at j = 553: u = 19 + 553*32 = 17715, B = 10203922, arrivals 155/209. -/
theorem cell4_arrivals :
    iter 155 10203922 = 1 ∧ iter 209 91835297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10203922 ↔ P 91835297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 208, value 2. -/
theorem cell4_meet : iter 208 10203922 = iter 208 91835297 := by
  decide +kernel
/-- Cell 5 at j = 553: u = 3 + 553*64 = 35395, B = 20387602, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 20387602 = 1 ∧ iter 99 183488417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20387602 ↔ P 183488417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 43103. -/
theorem cell5_meet : iter 39 20387602 = iter 39 183488417 := by
  decide +kernel
/-- Cell 6 at j = 553: u = 99 + 553*128 = 70883, B = 40828690, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 40828690 = 1 ∧ iter 119 367458209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40828690 ↔ P 367458209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 58331. -/
theorem cell6_meet : iter 57 40828690 = iter 57 367458209 := by
  decide +kernel
/-- Cell 7 at j = 553: u = 35 + 553*256 = 141603, B = 81563410, arrivals 147/147. -/
theorem cell7_arrivals :
    iter 147 81563410 = 1 ∧ iter 147 734070689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81563410 ↔ P 734070689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 12248327. -/
theorem cell7_meet : iter 17 81563410 = iter 17 734070689 := by
  decide +kernel
/-- Cell 8 at j = 553: u = 419 + 553*512 = 283555, B = 163327762, arrivals 83/83. -/
theorem cell8_arrivals :
    iter 83 163327762 = 1 ∧ iter 83 1469949857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163327762 ↔ P 1469949857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 9197561. -/
theorem cell8_meet : iter 20 163327762 = iter 20 1469949857 := by
  decide +kernel
/-- Cell 9 at j = 553: u = 675 + 553*1024 = 566947, B = 326561554, arrivals 206/206. -/
theorem cell9_arrivals :
    iter 206 326561554 = 1 ∧ iter 206 2939053985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326561554 ↔ P 2939053985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 9194915. -/
theorem cell9_meet : iter 21 326561554 = iter 21 2939053985 := by
  decide +kernel
/-- Cell 10 at j = 553: u = 163 + 553*2048 = 1132707, B = 652439314, arrivals 104/69. -/
theorem cell10_arrivals :
    iter 104 652439314 = 1 ∧ iter 69 5871953825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 652439314 ↔ P 5871953825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 652439314 ≠ iter k 5871953825 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 553: u = 1187 + 553*4096 = 2266275, B = 1305374482, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 1305374482 = 1 ∧ iter 116 11748370337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1305374482 ↔ P 11748370337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 176623760. -/
theorem cell11_meet : iter 33 1305374482 = iter 33 11748370337 := by
  decide +kernel
/-- Cell 12 at j = 553: u = 7331 + 553*8192 = 4537507, B = 2613604114, arrivals 171/171. -/
theorem cell12_arrivals :
    iter 171 2613604114 = 1 ∧ iter 171 23522437025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2613604114 ↔ P 23522437025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 45, value 2331083. -/
theorem cell12_meet : iter 45 2613604114 = iter 45 23522437025 := by
  decide +kernel
/-- Cell 13 at j = 553: u = 3235 + 553*16384 = 9063587, B = 5220626194, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 5220626194 = 1 ∧ iter 153 46985635745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5220626194 ↔ P 46985635745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 9312590. -/
theorem cell13_meet : iter 44 5220626194 = iter 44 46985635745 := by
  decide +kernel
/-- Cell 14 at j = 553: u = 11427 + 553*32768 = 18132131, B = 10444107538, arrivals 173/108. -/
theorem cell14_arrivals :
    iter 173 10444107538 = 1 ∧ iter 108 93996967841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10444107538 ↔ P 93996967841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10444107538 ≠ iter k 93996967841 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 553: u = 27811 + 553*131072 = 72510627, B = 41766121234, arrivals 148/121. -/
theorem cell16_arrivals :
    iter 148 41766121234 = 1 ∧ iter 121 375895091105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41766121234 ↔ P 375895091105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 41766121234 ≠ iter k 375895091105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 553: u = 224419 + 553*262144 = 145190051, B = 83629469458, arrivals 138/168. -/
theorem cell17_arrivals :
    iter 138 83629469458 = 1 ∧ iter 168 752665225121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83629469458 ↔ P 752665225121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 83629469458 = iter 167 752665225121 := by
  decide +kernel
/-- Cell 18 at j = 553: u = 93347 + 553*524288 = 290024611, B = 167054176018, arrivals 112/112. -/
theorem cell18_arrivals :
    iter 112 167054176018 = 1 ∧ iter 112 1503487584161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167054176018 ↔ P 1503487584161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 27936785. -/
theorem cell18_meet : iter 49 167054176018 = iter 49 1503487584161 := by
  decide +kernel
/-- Cell 28 at j = 553: u = 409824419 + 553*452984832 = 250910436515, B = 144524411432722, arrivals 220/220. -/
theorem cell28_arrivals :
    iter 220 144524411432722 = 1 ∧ iter 220 1300719702894497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144524411432722 ↔ P 1300719702894497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 45265929779. -/
theorem cell28_meet : iter 37 144524411432722 = iter 37 1300719702894497 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 553: [2, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2552338 ≠ iter k 22971041 ∧
    iter k 652439314 ≠ iter k 5871953825 ∧
    iter k 10444107538 ≠ iter k 93996967841 ∧
    iter k 41766121234 ≠ iter k 375895091105 :=
  ⟨cell2_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ553
