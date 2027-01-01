set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3666.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3666, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3666 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3666.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3666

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










/-- Cell 0 at j = 3666: u = 0 + 3666*2 = 7332, B = 4223314, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4223314 = 1 ∧ iter 119 38009825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4223314 ↔ P 38009825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 482150. -/
theorem cell0_meet : iter 38 4223314 = iter 38 38009825 := by
  decide +kernel
/-- Cell 1 at j = 3666: u = 1 + 3666*4 = 14665, B = 8447122, arrivals 74/74. -/
theorem cell1_arrivals :
    iter 74 8447122 = 1 ∧ iter 74 76024097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8447122 ↔ P 76024097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 1204085. -/
theorem cell1_meet : iter 25 8447122 = iter 25 76024097 := by
  decide +kernel
/-- Cell 2 at j = 3666: u = 7 + 3666*8 = 29335, B = 16897042, arrivals 86/216. -/
theorem cell2_arrivals :
    iter 86 16897042 = 1 ∧ iter 216 152073377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16897042 ↔ P 152073377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 215, value 2. -/
theorem cell2_meet : iter 215 16897042 = iter 215 152073377 := by
  decide +kernel
/-- Cell 3 at j = 3666: u = 11 + 3666*16 = 58667, B = 33792274, arrivals 106/179. -/
theorem cell3_arrivals :
    iter 106 33792274 = 1 ∧ iter 179 304130465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33792274 ↔ P 304130465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33792274 ≠ iter k 304130465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3666: u = 19 + 3666*32 = 117331, B = 67582738, arrivals 77/91. -/
theorem cell4_arrivals :
    iter 77 67582738 = 1 ∧ iter 91 608244641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67582738 ↔ P 608244641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 90, value 2. -/
theorem cell4_meet : iter 90 67582738 = iter 90 608244641 := by
  decide +kernel
/-- Cell 5 at j = 3666: u = 3 + 3666*64 = 234627, B = 135145234, arrivals 162/162. -/
theorem cell5_arrivals :
    iter 162 135145234 = 1 ∧ iter 162 1216307105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135145234 ↔ P 1216307105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 16254074. -/
theorem cell5_meet : iter 30 135145234 = iter 30 1216307105 := by
  decide +kernel
/-- Cell 6 at j = 3666: u = 99 + 3666*128 = 469347, B = 270343954, arrivals 182/93. -/
theorem cell6_arrivals :
    iter 182 270343954 = 1 ∧ iter 93 2433095585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270343954 ↔ P 2433095585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 270343954 ≠ iter k 2433095585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3666: u = 35 + 3666*256 = 938531, B = 540593938, arrivals 110/183. -/
theorem cell7_arrivals :
    iter 110 540593938 = 1 ∧ iter 183 4865345441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540593938 ↔ P 4865345441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 540593938 ≠ iter k 4865345441 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3666: u = 419 + 3666*512 = 1877411, B = 1081388818, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 1081388818 = 1 ∧ iter 95 9732499361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1081388818 ↔ P 9732499361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 182690417. -/
theorem cell8_meet : iter 20 1081388818 = iter 20 9732499361 := by
  decide +kernel
/-- Cell 9 at j = 3666: u = 675 + 3666*1024 = 3754659, B = 2162683666, arrivals 96/96. -/
theorem cell9_arrivals :
    iter 96 2162683666 = 1 ∧ iter 96 19464152993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2162683666 ↔ P 19464152993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 89, value 128. -/
theorem cell9_meet : iter 89 2162683666 = iter 89 19464152993 := by
  decide +kernel
/-- Cell 10 at j = 3666: u = 163 + 3666*2048 = 7508131, B = 4324683538, arrivals 224/186. -/
theorem cell10_arrivals :
    iter 224 4324683538 = 1 ∧ iter 186 38922151841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4324683538 ↔ P 38922151841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 223, value 2. -/
theorem cell10_meet : iter 223 4324683538 = iter 223 38922151841 := by
  decide +kernel
/-- Cell 11 at j = 3666: u = 1187 + 3666*4096 = 15017123, B = 8649862930, arrivals 103/187. -/
theorem cell11_arrivals :
    iter 103 8649862930 = 1 ∧ iter 187 77848766369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8649862930 ↔ P 77848766369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 8649862930 = iter 186 77848766369 := by
  decide +kernel
/-- Cell 12 at j = 3666: u = 7331 + 3666*8192 = 30039203, B = 17302581010, arrivals 99/272. -/
theorem cell12_arrivals :
    iter 99 17302581010 = 1 ∧ iter 272 155723229089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17302581010 ↔ P 155723229089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17302581010 ≠ iter k 155723229089 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3666: u = 3235 + 3666*16384 = 60066979, B = 34598579986, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 34598579986 = 1 ∧ iter 170 311387219873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34598579986 ↔ P 311387219873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 61094. -/
theorem cell13_meet : iter 73 34598579986 = iter 73 311387219873 := by
  decide +kernel
/-- Cell 14 at j = 3666: u = 11427 + 3666*32768 = 120138915, B = 69200015122, arrivals 198/209. -/
theorem cell14_arrivals :
    iter 198 69200015122 = 1 ∧ iter 209 622800136097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69200015122 ↔ P 622800136097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69200015122 ≠ iter k 622800136097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3666: u = 27811 + 3666*131072 = 480537763, B = 276789751570, arrivals 219/230. -/
theorem cell16_arrivals :
    iter 219 276789751570 = 1 ∧ iter 230 2491107764129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276789751570 ↔ P 2491107764129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276789751570 ≠ iter k 2491107764129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3666: u = 224419 + 3666*262144 = 961244323, B = 553676730130, arrivals 220/136. -/
theorem cell17_arrivals :
    iter 220 553676730130 = 1 ∧ iter 136 4983090571169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553676730130 ↔ P 4983090571169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 553676730130 = iter 219 4983090571169 := by
  decide +kernel
/-- Cell 18 at j = 3666: u = 93347 + 3666*524288 = 1922133155, B = 1107148697362, arrivals 194/202. -/
theorem cell18_arrivals :
    iter 194 1107148697362 = 1 ∧ iter 202 9964338276257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1107148697362 ↔ P 9964338276257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1107148697362 = iter 201 9964338276257 := by
  decide +kernel
/-- Cell 28 at j = 3666: u = 409824419 + 3666*452984832 = 1661052218531, B = 956766077873938, arrivals 145/340. -/
theorem cell28_arrivals :
    iter 145 956766077873938 = 1 ∧ iter 340 8610894700865441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956766077873938 ↔ P 8610894700865441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 956766077873938 ≠ iter k 8610894700865441 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3666: [3, 6, 7, 12, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 33792274 ≠ iter k 304130465 ∧
    iter k 270343954 ≠ iter k 2433095585 ∧
    iter k 540593938 ≠ iter k 4865345441 ∧
    iter k 17302581010 ≠ iter k 155723229089 ∧
    iter k 69200015122 ≠ iter k 622800136097 ∧
    iter k 276789751570 ≠ iter k 2491107764129 ∧
    iter k 956766077873938 ≠ iter k 8610894700865441 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3666
