set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3911.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3911, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3911 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3911.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3911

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










/-- Cell 0 at j = 3911: u = 0 + 3911*2 = 7822, B = 4505554, arrivals 165/203. -/
theorem cell0_arrivals :
    iter 165 4505554 = 1 ∧ iter 203 40549985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4505554 ↔ P 40549985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 202, value 2. -/
theorem cell0_meet : iter 202 4505554 = iter 202 40549985 := by
  decide +kernel
/-- Cell 1 at j = 3911: u = 1 + 3911*4 = 15645, B = 9011602, arrivals 101/77. -/
theorem cell1_arrivals :
    iter 101 9011602 = 1 ∧ iter 77 81104417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9011602 ↔ P 81104417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 100, value 2. -/
theorem cell1_meet : iter 100 9011602 = iter 100 81104417 := by
  decide +kernel
/-- Cell 2 at j = 3911: u = 7 + 3911*8 = 31295, B = 18026002, arrivals 110/110. -/
theorem cell2_arrivals :
    iter 110 18026002 = 1 ∧ iter 110 162234017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18026002 ↔ P 162234017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 24, value 5138984. -/
theorem cell2_meet : iter 24 18026002 = iter 24 162234017 := by
  decide +kernel
/-- Cell 3 at j = 3911: u = 11 + 3911*16 = 62587, B = 36050194, arrivals 133/111. -/
theorem cell3_arrivals :
    iter 133 36050194 = 1 ∧ iter 111 324451745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36050194 ↔ P 324451745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 36050194 = iter 132 324451745 := by
  decide +kernel
/-- Cell 4 at j = 3911: u = 19 + 3911*32 = 125171, B = 72098578, arrivals 196/150. -/
theorem cell4_arrivals :
    iter 196 72098578 = 1 ∧ iter 150 648887201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72098578 ↔ P 648887201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 195, value 2. -/
theorem cell4_meet : iter 195 72098578 = iter 195 648887201 := by
  decide +kernel
/-- Cell 5 at j = 3911: u = 3 + 3911*64 = 250307, B = 144176914, arrivals 151/197. -/
theorem cell5_arrivals :
    iter 151 144176914 = 1 ∧ iter 197 1297592225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144176914 ↔ P 1297592225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 196, value 2. -/
theorem cell5_meet : iter 196 144176914 = iter 196 1297592225 := by
  decide +kernel
/-- Cell 6 at j = 3911: u = 99 + 3911*128 = 500707, B = 288407314, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 288407314 = 1 ∧ iter 133 2595665825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288407314 ↔ P 2595665825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 82, value 6527. -/
theorem cell6_meet : iter 82 288407314 = iter 82 2595665825 := by
  decide +kernel
/-- Cell 7 at j = 3911: u = 35 + 3911*256 = 1001251, B = 576720658, arrivals 72/134. -/
theorem cell7_arrivals :
    iter 72 576720658 = 1 ∧ iter 134 5190485921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576720658 ↔ P 5190485921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 133, value 2. -/
theorem cell7_meet : iter 133 576720658 = iter 133 5190485921 := by
  decide +kernel
/-- Cell 8 at j = 3911: u = 419 + 3911*512 = 2002851, B = 1153642258, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1153642258 = 1 ∧ iter 108 10382780321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153642258 ↔ P 10382780321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 58, value 91565. -/
theorem cell8_meet : iter 58 1153642258 = iter 58 10382780321 := by
  decide +kernel
/-- Cell 9 at j = 3911: u = 675 + 3911*1024 = 4005539, B = 2307190546, arrivals 136/120. -/
theorem cell9_arrivals :
    iter 136 2307190546 = 1 ∧ iter 120 20764714913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2307190546 ↔ P 20764714913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 2307190546 = iter 135 20764714913 := by
  decide +kernel
/-- Cell 10 at j = 3911: u = 163 + 3911*2048 = 8009891, B = 4613697298, arrivals 213/240. -/
theorem cell10_arrivals :
    iter 213 4613697298 = 1 ∧ iter 240 41523275681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4613697298 ↔ P 41523275681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4613697298 ≠ iter k 41523275681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3911: u = 1187 + 3911*4096 = 16020643, B = 9227890450, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 9227890450 = 1 ∧ iter 138 83051014049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9227890450 ↔ P 83051014049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 55, value 1953110. -/
theorem cell11_meet : iter 55 9227890450 = iter 55 83051014049 := by
  decide +kernel
/-- Cell 12 at j = 3911: u = 7331 + 3911*8192 = 32046243, B = 18458636050, arrivals 120/196. -/
theorem cell12_arrivals :
    iter 120 18458636050 = 1 ∧ iter 196 166127724449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18458636050 ↔ P 166127724449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 18458636050 = iter 195 166127724449 := by
  decide +kernel
/-- Cell 13 at j = 3911: u = 3235 + 3911*16384 = 64081059, B = 36910690066, arrivals 205/143. -/
theorem cell13_arrivals :
    iter 205 36910690066 = 1 ∧ iter 143 332196210593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36910690066 ↔ P 332196210593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 204, value 2. -/
theorem cell13_meet : iter 204 36910690066 = iter 204 332196210593 := by
  decide +kernel
/-- Cell 14 at j = 3911: u = 11427 + 3911*32768 = 128167075, B = 73824235282, arrivals 141/179. -/
theorem cell14_arrivals :
    iter 141 73824235282 = 1 ∧ iter 179 664418117537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73824235282 ↔ P 664418117537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 73824235282 = iter 178 664418117537 := by
  decide +kernel
/-- Cell 16 at j = 3911: u = 27811 + 3911*131072 = 512650403, B = 295286632210, arrivals 92/146. -/
theorem cell16_arrivals :
    iter 92 295286632210 = 1 ∧ iter 146 2657579689889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295286632210 ↔ P 2657579689889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 295286632210 = iter 145 2657579689889 := by
  decide +kernel
/-- Cell 17 at j = 3911: u = 224419 + 3911*262144 = 1025469603, B = 590670491410, arrivals 239/163. -/
theorem cell17_arrivals :
    iter 239 590670491410 = 1 ∧ iter 163 5316034422689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590670491410 ↔ P 5316034422689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 590670491410 = iter 238 5316034422689 := by
  decide +kernel
/-- Cell 18 at j = 3911: u = 93347 + 3911*524288 = 2050583715, B = 1181136219922, arrivals 191/148. -/
theorem cell18_arrivals :
    iter 191 1181136219922 = 1 ∧ iter 148 10630225979297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181136219922 ↔ P 10630225979297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1181136219922 ≠ iter k 10630225979297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3911: u = 409824419 + 3911*452984832 = 1772033502371, B = 1020691297365778, arrivals 215/169. -/
theorem cell28_arrivals :
    iter 215 1020691297365778 = 1 ∧ iter 169 9186221676292001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020691297365778 ↔ P 9186221676292001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1020691297365778 = iter 214 9186221676292001 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3911: [10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4613697298 ≠ iter k 41523275681 ∧
    iter k 1181136219922 ≠ iter k 10630225979297 :=
  ⟨cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3911
