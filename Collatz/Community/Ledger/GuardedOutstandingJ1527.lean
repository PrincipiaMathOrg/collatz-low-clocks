set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1527.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1527, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1527 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1527.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1527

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










/-- Cell 0 at j = 1527: u = 0 + 1527*2 = 3054, B = 1759186, arrivals 67/143. -/
theorem cell0_arrivals :
    iter 67 1759186 = 1 ∧ iter 143 15832673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1759186 ↔ P 15832673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 142, value 2. -/
theorem cell0_meet : iter 142 1759186 = iter 142 15832673 := by
  decide +kernel
/-- Cell 1 at j = 1527: u = 1 + 1527*4 = 6109, B = 3518866, arrivals 98/171. -/
theorem cell1_arrivals :
    iter 98 3518866 = 1 ∧ iter 171 31669793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3518866 ↔ P 31669793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3518866 ≠ iter k 31669793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1527: u = 7 + 1527*8 = 12223, B = 7040530, arrivals 164/107. -/
theorem cell2_arrivals :
    iter 164 7040530 = 1 ∧ iter 107 63364769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7040530 ↔ P 63364769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7040530 ≠ iter k 63364769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1527: u = 11 + 1527*16 = 24443, B = 14079250, arrivals 211/192. -/
theorem cell3_arrivals :
    iter 211 14079250 = 1 ∧ iter 192 126713249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14079250 ↔ P 126713249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14079250 ≠ iter k 126713249 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1527: u = 19 + 1527*32 = 48883, B = 28156690, arrivals 117/117. -/
theorem cell4_arrivals :
    iter 117 28156690 = 1 ∧ iter 117 253410209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28156690 ↔ P 253410209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 4285973. -/
theorem cell4_meet : iter 36 28156690 = iter 36 253410209 := by
  decide +kernel
/-- Cell 5 at j = 1527: u = 3 + 1527*64 = 97731, B = 56293138, arrivals 148/148. -/
theorem cell5_arrivals :
    iter 148 56293138 = 1 ∧ iter 148 506638241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56293138 ↔ P 506638241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 602498. -/
theorem cell5_meet : iter 43 56293138 = iter 43 506638241 := by
  decide +kernel
/-- Cell 6 at j = 1527: u = 99 + 1527*128 = 195555, B = 112639762, arrivals 214/76. -/
theorem cell6_arrivals :
    iter 214 112639762 = 1 ∧ iter 76 1013757857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112639762 ↔ P 1013757857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 213, value 2. -/
theorem cell6_meet : iter 213 112639762 = iter 213 1013757857 := by
  decide +kernel
/-- Cell 7 at j = 1527: u = 35 + 1527*256 = 390947, B = 225185554, arrivals 234/107. -/
theorem cell7_arrivals :
    iter 234 225185554 = 1 ∧ iter 107 2026669985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225185554 ↔ P 2026669985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 225185554 ≠ iter k 2026669985 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1527: u = 419 + 1527*512 = 782243, B = 450572050, arrivals 94/170. -/
theorem cell8_arrivals :
    iter 94 450572050 = 1 ∧ iter 170 4055148449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 450572050 ↔ P 4055148449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 169, value 2. -/
theorem cell8_meet : iter 169 450572050 = iter 169 4055148449 := by
  decide +kernel
/-- Cell 9 at j = 1527: u = 675 + 1527*1024 = 1564323, B = 901050130, arrivals 133/141. -/
theorem cell9_arrivals :
    iter 133 901050130 = 1 ∧ iter 141 8109451169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 901050130 ↔ P 8109451169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 140, value 2. -/
theorem cell9_meet : iter 140 901050130 = iter 140 8109451169 := by
  decide +kernel
/-- Cell 10 at j = 1527: u = 163 + 1527*2048 = 3127459, B = 1801416466, arrivals 153/142. -/
theorem cell10_arrivals :
    iter 153 1801416466 = 1 ∧ iter 142 16212748193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1801416466 ↔ P 16212748193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1801416466 ≠ iter k 16212748193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1527: u = 1187 + 1527*4096 = 6255779, B = 3603328786, arrivals 97/97. -/
theorem cell11_arrivals :
    iter 97 3603328786 = 1 ∧ iter 97 32429959073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3603328786 ↔ P 32429959073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 39, value 2539316. -/
theorem cell11_meet : iter 39 3603328786 = iter 39 32429959073 := by
  decide +kernel
/-- Cell 12 at j = 1527: u = 7331 + 1527*8192 = 12516515, B = 7209512722, arrivals 201/174. -/
theorem cell12_arrivals :
    iter 201 7209512722 = 1 ∧ iter 174 64885614497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7209512722 ↔ P 64885614497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7209512722 ≠ iter k 64885614497 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1527: u = 3235 + 1527*16384 = 25021603, B = 14412443410, arrivals 137/145. -/
theorem cell13_arrivals :
    iter 137 14412443410 = 1 ∧ iter 145 129711990689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14412443410 ↔ P 129711990689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 2. -/
theorem cell13_meet : iter 144 14412443410 = iter 144 129711990689 := by
  decide +kernel
/-- Cell 14 at j = 1527: u = 11427 + 1527*32768 = 50048163, B = 28827741970, arrivals 138/241. -/
theorem cell14_arrivals :
    iter 138 28827741970 = 1 ∧ iter 241 259449677729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28827741970 ↔ P 259449677729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 28827741970 ≠ iter k 259449677729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1527: u = 27811 + 1527*131072 = 200174755, B = 115300658962, arrivals 186/186. -/
theorem cell16_arrivals :
    iter 186 115300658962 = 1 ∧ iter 186 1037705930657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115300658962 ↔ P 1037705930657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 96300992. -/
theorem cell16_meet : iter 34 115300658962 = iter 34 1037705930657 := by
  decide +kernel
/-- Cell 17 at j = 1527: u = 224419 + 1527*262144 = 400518307, B = 230698544914, arrivals 214/133. -/
theorem cell17_arrivals :
    iter 214 230698544914 = 1 ∧ iter 133 2076286904225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230698544914 ↔ P 2076286904225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 230698544914 ≠ iter k 2076286904225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1527: u = 93347 + 1527*524288 = 800681123, B = 461192326930, arrivals 188/245. -/
theorem cell18_arrivals :
    iter 188 461192326930 = 1 ∧ iter 245 4150730942369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461192326930 ↔ P 4150730942369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 461192326930 ≠ iter k 4150730942369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1527: u = 409824419 + 1527*452984832 = 692117662883, B = 398659773820690, arrivals 207/147. -/
theorem cell28_arrivals :
    iter 207 398659773820690 = 1 ∧ iter 147 3587937964386209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398659773820690 ↔ P 3587937964386209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 206, value 2. -/
theorem cell28_meet : iter 206 398659773820690 = iter 206 3587937964386209 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1527: [1, 2, 3, 7, 10, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3518866 ≠ iter k 31669793 ∧
    iter k 7040530 ≠ iter k 63364769 ∧
    iter k 14079250 ≠ iter k 126713249 ∧
    iter k 225185554 ≠ iter k 2026669985 ∧
    iter k 1801416466 ≠ iter k 16212748193 ∧
    iter k 7209512722 ≠ iter k 64885614497 ∧
    iter k 28827741970 ≠ iter k 259449677729 ∧
    iter k 230698544914 ≠ iter k 2076286904225 ∧
    iter k 461192326930 ≠ iter k 4150730942369 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1527
