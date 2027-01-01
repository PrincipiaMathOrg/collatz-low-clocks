set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4041.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4041, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4041 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4041.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4041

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










/-- Cell 0 at j = 4041: u = 0 + 4041*2 = 8082, B = 4655314, arrivals 62/165. -/
theorem cell0_arrivals :
    iter 62 4655314 = 1 ∧ iter 165 41897825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4655314 ↔ P 41897825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4655314 ≠ iter k 41897825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4041: u = 1 + 4041*4 = 16165, B = 9311122, arrivals 90/166. -/
theorem cell1_arrivals :
    iter 90 9311122 = 1 ∧ iter 166 83800097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9311122 ↔ P 83800097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 9311122 = iter 165 83800097 := by
  decide +kernel
/-- Cell 2 at j = 4041: u = 7 + 4041*8 = 32335, B = 18625042, arrivals 64/110. -/
theorem cell2_arrivals :
    iter 64 18625042 = 1 ∧ iter 110 167625377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18625042 ↔ P 167625377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 18625042 = iter 109 167625377 := by
  decide +kernel
/-- Cell 3 at j = 4041: u = 11 + 4041*16 = 64667, B = 37248274, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 37248274 = 1 ∧ iter 138 335234465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37248274 ↔ P 335234465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 431531. -/
theorem cell3_meet : iter 73 37248274 = iter 73 335234465 := by
  decide +kernel
/-- Cell 4 at j = 4041: u = 19 + 4041*32 = 129331, B = 74494738, arrivals 131/93. -/
theorem cell4_arrivals :
    iter 131 74494738 = 1 ∧ iter 93 670452641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74494738 ↔ P 670452641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 130, value 2. -/
theorem cell4_meet : iter 130 74494738 = iter 130 670452641 := by
  decide +kernel
/-- Cell 5 at j = 4041: u = 3 + 4041*64 = 258627, B = 148969234, arrivals 113/94. -/
theorem cell5_arrivals :
    iter 113 148969234 = 1 ∧ iter 94 1340723105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148969234 ↔ P 1340723105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 148969234 ≠ iter k 1340723105 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4041: u = 99 + 4041*128 = 517347, B = 297991954, arrivals 217/217. -/
theorem cell6_arrivals :
    iter 217 297991954 = 1 ∧ iter 217 2681927585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297991954 ↔ P 2681927585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 50342924. -/
theorem cell6_meet : iter 20 297991954 = iter 20 2681927585 := by
  decide +kernel
/-- Cell 7 at j = 4041: u = 35 + 4041*256 = 1034531, B = 595889938, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 595889938 = 1 ∧ iter 172 5363009441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 595889938 ↔ P 5363009441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 89484419. -/
theorem cell7_meet : iter 17 595889938 = iter 17 5363009441 := by
  decide +kernel
/-- Cell 8 at j = 4041: u = 419 + 4041*512 = 2069411, B = 1191980818, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 1191980818 = 1 ∧ iter 97 10727827361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1191980818 ↔ P 10727827361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 67124630. -/
theorem cell8_meet : iter 20 1191980818 = iter 20 10727827361 := by
  decide +kernel
/-- Cell 9 at j = 4041: u = 675 + 4041*1024 = 4138659, B = 2383867666, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 2383867666 = 1 ∧ iter 98 21454808993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2383867666 ↔ P 21454808993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 67121984. -/
theorem cell9_meet : iter 21 2383867666 = iter 21 21454808993 := by
  decide +kernel
/-- Cell 10 at j = 4041: u = 163 + 4041*2048 = 8276131, B = 4767051538, arrivals 194/137. -/
theorem cell10_arrivals :
    iter 194 4767051538 = 1 ∧ iter 137 42903463841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4767051538 ↔ P 42903463841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4767051538 ≠ iter k 42903463841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4041: u = 1187 + 4041*4096 = 16553123, B = 9534598930, arrivals 198/198. -/
theorem cell11_arrivals :
    iter 198 9534598930 = 1 ∧ iter 198 85811390369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9534598930 ↔ P 85811390369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 4251971. -/
theorem cell11_meet : iter 46 9534598930 = iter 46 85811390369 := by
  decide +kernel
/-- Cell 12 at j = 4041: u = 7331 + 4041*8192 = 33111203, B = 19072053010, arrivals 101/223. -/
theorem cell12_arrivals :
    iter 101 19072053010 = 1 ∧ iter 223 171648477089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19072053010 ↔ P 171648477089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 19072053010 = iter 222 171648477089 := by
  decide +kernel
/-- Cell 13 at j = 4041: u = 3235 + 4041*16384 = 66210979, B = 38137523986, arrivals 121/121. -/
theorem cell13_arrivals :
    iter 121 38137523986 = 1 ∧ iter 121 343237715873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38137523986 ↔ P 343237715873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 191118494. -/
theorem cell13_meet : iter 33 38137523986 = iter 33 343237715873 := by
  decide +kernel
/-- Cell 14 at j = 4041: u = 11427 + 4041*32768 = 132426915, B = 76277903122, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 76277903122 = 1 ∧ iter 187 686501128097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76277903122 ↔ P 686501128097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 9829907. -/
theorem cell14_meet : iter 89 76277903122 = iter 89 686501128097 := by
  decide +kernel
/-- Cell 16 at j = 4041: u = 27811 + 4041*131072 = 529689763, B = 305101303570, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 305101303570 = 1 ∧ iter 143 2745911732129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305101303570 ↔ P 2745911732129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 35957. -/
theorem cell16_meet : iter 88 305101303570 = iter 88 2745911732129 := by
  decide +kernel
/-- Cell 17 at j = 4041: u = 224419 + 4041*262144 = 1059548323, B = 610299834130, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 610299834130 = 1 ∧ iter 182 5492698507169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610299834130 ↔ P 5492698507169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 176, value 20. -/
theorem cell17_meet : iter 176 610299834130 = iter 176 5492698507169 := by
  decide +kernel
/-- Cell 18 at j = 4041: u = 93347 + 4041*524288 = 2118741155, B = 1220394905362, arrivals 183/126. -/
theorem cell18_arrivals :
    iter 183 1220394905362 = 1 ∧ iter 126 10983554148257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220394905362 ↔ P 10983554148257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1220394905362 ≠ iter k 10983554148257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4041: u = 409824419 + 4041*452984832 = 1830921530531, B = 1054610801585938, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1054610801585938 = 1 ∧ iter 234 9491497214273441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1054610801585938 ↔ P 9491497214273441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 743198747762. -/
theorem cell28_meet : iter 39 1054610801585938 = iter 39 9491497214273441 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4041: [0, 5, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4655314 ≠ iter k 41897825 ∧
    iter k 148969234 ≠ iter k 1340723105 ∧
    iter k 4767051538 ≠ iter k 42903463841 ∧
    iter k 1220394905362 ≠ iter k 10983554148257 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4041
