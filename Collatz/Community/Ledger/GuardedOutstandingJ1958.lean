set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1958.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1958, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1958 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1958.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1958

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










/-- Cell 0 at j = 1958: u = 0 + 1958*2 = 3916, B = 2255698, arrivals 91/172. -/
theorem cell0_arrivals :
    iter 91 2255698 = 1 ∧ iter 172 20301281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2255698 ↔ P 20301281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2255698 ≠ iter k 20301281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1958: u = 1 + 1958*4 = 7833, B = 4511890, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4511890 = 1 ∧ iter 92 40607009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4511890 ↔ P 40607009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 254081. -/
theorem cell1_meet : iter 20 4511890 = iter 20 40607009 := by
  decide +kernel
/-- Cell 2 at j = 1958: u = 7 + 1958*8 = 15671, B = 9026578, arrivals 47/185. -/
theorem cell2_arrivals :
    iter 47 9026578 = 1 ∧ iter 185 81239201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9026578 ↔ P 81239201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 184, value 2. -/
theorem cell2_meet : iter 184 9026578 = iter 184 81239201 := by
  decide +kernel
/-- Cell 3 at j = 1958: u = 11 + 1958*16 = 31339, B = 18051346, arrivals 78/148. -/
theorem cell3_arrivals :
    iter 78 18051346 = 1 ∧ iter 148 162462113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18051346 ↔ P 162462113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 147, value 2. -/
theorem cell3_meet : iter 147 18051346 = iter 147 162462113 := by
  decide +kernel
/-- Cell 4 at j = 1958: u = 19 + 1958*32 = 62675, B = 36100882, arrivals 79/168. -/
theorem cell4_arrivals :
    iter 79 36100882 = 1 ∧ iter 168 324907937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36100882 ↔ P 324907937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36100882 ≠ iter k 324907937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1958: u = 3 + 1958*64 = 125315, B = 72181522, arrivals 142/96. -/
theorem cell5_arrivals :
    iter 142 72181522 = 1 ∧ iter 96 649633697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72181522 ↔ P 649633697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 72181522 = iter 141 649633697 := by
  decide +kernel
/-- Cell 6 at j = 1958: u = 99 + 1958*128 = 250723, B = 144416530, arrivals 135/170. -/
theorem cell6_arrivals :
    iter 135 144416530 = 1 ∧ iter 170 1299748769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144416530 ↔ P 1299748769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 144416530 ≠ iter k 1299748769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1958: u = 35 + 1958*256 = 501283, B = 288739090, arrivals 144/82. -/
theorem cell7_arrivals :
    iter 144 288739090 = 1 ∧ iter 82 2598651809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288739090 ↔ P 2598651809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 143, value 2. -/
theorem cell7_meet : iter 143 288739090 = iter 143 2598651809 := by
  decide +kernel
/-- Cell 8 at j = 1958: u = 419 + 1958*512 = 1002915, B = 577679122, arrivals 153/115. -/
theorem cell8_arrivals :
    iter 153 577679122 = 1 ∧ iter 115 5199112097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577679122 ↔ P 5199112097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 577679122 = iter 152 5199112097 := by
  decide +kernel
/-- Cell 9 at j = 1958: u = 675 + 1958*1024 = 2005667, B = 1155264274, arrivals 154/173. -/
theorem cell9_arrivals :
    iter 154 1155264274 = 1 ∧ iter 173 10397378465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155264274 ↔ P 10397378465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1155264274 ≠ iter k 10397378465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1958: u = 163 + 1958*2048 = 4010147, B = 2309844754, arrivals 85/147. -/
theorem cell10_arrivals :
    iter 85 2309844754 = 1 ∧ iter 147 20788602785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2309844754 ↔ P 20788602785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2309844754 = iter 146 20788602785 := by
  decide +kernel
/-- Cell 11 at j = 1958: u = 1187 + 1958*4096 = 8021155, B = 4620185362, arrivals 183/213. -/
theorem cell11_arrivals :
    iter 183 4620185362 = 1 ∧ iter 213 41581668257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4620185362 ↔ P 41581668257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 212, value 2. -/
theorem cell11_meet : iter 212 4620185362 = iter 212 41581668257 := by
  decide +kernel
/-- Cell 12 at j = 1958: u = 7331 + 1958*8192 = 16047267, B = 9243225874, arrivals 187/157. -/
theorem cell12_arrivals :
    iter 187 9243225874 = 1 ∧ iter 157 83189032865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9243225874 ↔ P 83189032865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 9243225874 = iter 186 83189032865 := by
  decide +kernel
/-- Cell 13 at j = 1958: u = 3235 + 1958*16384 = 32083107, B = 18479869714, arrivals 196/234. -/
theorem cell13_arrivals :
    iter 196 18479869714 = 1 ∧ iter 234 166318827425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18479869714 ↔ P 166318827425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 18479869714 = iter 233 166318827425 := by
  decide +kernel
/-- Cell 14 at j = 1958: u = 11427 + 1958*32768 = 64171171, B = 36962594578, arrivals 178/89. -/
theorem cell14_arrivals :
    iter 178 36962594578 = 1 ∧ iter 89 332663351201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36962594578 ↔ P 332663351201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36962594578 ≠ iter k 332663351201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1958: u = 27811 + 1958*131072 = 256666787, B = 147840069394, arrivals 188/188. -/
theorem cell16_arrivals :
    iter 188 147840069394 = 1 ∧ iter 188 1330560624545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147840069394 ↔ P 1330560624545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 20860517. -/
theorem cell16_meet : iter 54 147840069394 = iter 54 1330560624545 := by
  decide +kernel
/-- Cell 17 at j = 1958: u = 224419 + 1958*262144 = 513502371, B = 295777365778, arrivals 116/162. -/
theorem cell17_arrivals :
    iter 116 295777365778 = 1 ∧ iter 162 2661996292001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295777365778 ↔ P 2661996292001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 295777365778 = iter 161 2661996292001 := by
  decide +kernel
/-- Cell 18 at j = 1958: u = 93347 + 1958*524288 = 1026649251, B = 591349968658, arrivals 201/228. -/
theorem cell18_arrivals :
    iter 201 591349968658 = 1 ∧ iter 228 5322149717921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591349968658 ↔ P 5322149717921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 591349968658 ≠ iter k 5322149717921 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1958: u = 409824419 + 1958*452984832 = 887354125475, B = 511115976273682, arrivals 217/168. -/
theorem cell28_arrivals :
    iter 217 511115976273682 = 1 ∧ iter 168 4600043786463137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511115976273682 ↔ P 4600043786463137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 511115976273682 ≠ iter k 4600043786463137 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1958: [0, 4, 6, 9, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2255698 ≠ iter k 20301281 ∧
    iter k 36100882 ≠ iter k 324907937 ∧
    iter k 144416530 ≠ iter k 1299748769 ∧
    iter k 1155264274 ≠ iter k 10397378465 ∧
    iter k 36962594578 ≠ iter k 332663351201 ∧
    iter k 591349968658 ≠ iter k 5322149717921 ∧
    iter k 511115976273682 ≠ iter k 4600043786463137 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1958
