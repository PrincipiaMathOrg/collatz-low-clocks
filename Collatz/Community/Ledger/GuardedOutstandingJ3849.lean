set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3849.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3849, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3849 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3849.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3849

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










/-- Cell 0 at j = 3849: u = 0 + 3849*2 = 7698, B = 4434130, arrivals 95/95. -/
theorem cell0_arrivals :
    iter 95 4434130 = 1 ∧ iter 95 39907169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4434130 ↔ P 39907169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 799949. -/
theorem cell0_meet : iter 31 4434130 = iter 31 39907169 := by
  decide +kernel
/-- Cell 1 at j = 3849: u = 1 + 3849*4 = 15397, B = 8868754, arrivals 120/185. -/
theorem cell1_arrivals :
    iter 120 8868754 = 1 ∧ iter 185 79818785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8868754 ↔ P 79818785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8868754 ≠ iter k 79818785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3849: u = 7 + 3849*8 = 30799, B = 17740306, arrivals 113/97. -/
theorem cell2_arrivals :
    iter 113 17740306 = 1 ∧ iter 97 159662753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17740306 ↔ P 159662753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 17740306 = iter 112 159662753 := by
  decide +kernel
/-- Cell 3 at j = 3849: u = 11 + 3849*16 = 61595, B = 35478802, arrivals 233/114. -/
theorem cell3_arrivals :
    iter 233 35478802 = 1 ∧ iter 114 319309217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35478802 ↔ P 319309217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35478802 ≠ iter k 319309217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3849: u = 19 + 3849*32 = 123187, B = 70955794, arrivals 272/77. -/
theorem cell4_arrivals :
    iter 272 70955794 = 1 ∧ iter 77 638602145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70955794 ↔ P 638602145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70955794 ≠ iter k 638602145 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3849: u = 3 + 3849*64 = 246339, B = 141891346, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 141891346 = 1 ∧ iter 143 1277022113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141891346 ↔ P 1277022113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 23971202. -/
theorem cell5_meet : iter 20 141891346 = iter 20 1277022113 := by
  decide +kernel
/-- Cell 6 at j = 3849: u = 99 + 3849*128 = 492771, B = 283836178, arrivals 101/101. -/
theorem cell6_arrivals :
    iter 101 283836178 = 1 ∧ iter 101 2554525601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283836178 ↔ P 2554525601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 94, value 128. -/
theorem cell6_meet : iter 94 283836178 = iter 94 2554525601 := by
  decide +kernel
/-- Cell 7 at j = 3849: u = 35 + 3849*256 = 985379, B = 567578386, arrivals 210/210. -/
theorem cell7_arrivals :
    iter 210 567578386 = 1 ∧ iter 210 5108205473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 567578386 ↔ P 5108205473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 85232891. -/
theorem cell7_meet : iter 17 567578386 = iter 17 5108205473 := by
  decide +kernel
/-- Cell 8 at j = 3849: u = 419 + 3849*512 = 1971107, B = 1135357714, arrivals 135/135. -/
theorem cell8_arrivals :
    iter 135 1135357714 = 1 ∧ iter 135 10218219425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135357714 ↔ P 10218219425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 63935984. -/
theorem cell8_meet : iter 20 1135357714 = iter 20 10218219425 := by
  decide +kernel
/-- Cell 9 at j = 3849: u = 675 + 3849*1024 = 3942051, B = 2270621458, arrivals 239/239. -/
theorem cell9_arrivals :
    iter 239 2270621458 = 1 ∧ iter 239 20435593121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2270621458 ↔ P 20435593121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 63933338. -/
theorem cell9_meet : iter 21 2270621458 = iter 21 20435593121 := by
  decide +kernel
/-- Cell 10 at j = 3849: u = 163 + 3849*2048 = 7882915, B = 4540559122, arrivals 105/105. -/
theorem cell10_arrivals :
    iter 105 4540559122 = 1 ∧ iter 105 40865032097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4540559122 ↔ P 40865032097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 98, value 128. -/
theorem cell10_meet : iter 98 4540559122 = iter 98 40865032097 := by
  decide +kernel
/-- Cell 11 at j = 3849: u = 1187 + 3849*4096 = 15766691, B = 9081614098, arrivals 106/168. -/
theorem cell11_arrivals :
    iter 106 9081614098 = 1 ∧ iter 168 81734526881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9081614098 ↔ P 81734526881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 167, value 2. -/
theorem cell11_meet : iter 167 9081614098 = iter 167 81734526881 := by
  decide +kernel
/-- Cell 12 at j = 3849: u = 7331 + 3849*8192 = 31538339, B = 18166083346, arrivals 107/191. -/
theorem cell12_arrivals :
    iter 107 18166083346 = 1 ∧ iter 191 163494750113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18166083346 ↔ P 163494750113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 18166083346 = iter 190 163494750113 := by
  decide +kernel
/-- Cell 13 at j = 3849: u = 3235 + 3849*16384 = 63065251, B = 36325584658, arrivals 178/178. -/
theorem cell13_arrivals :
    iter 178 36325584658 = 1 ∧ iter 178 326930261921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36325584658 ↔ P 326930261921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 121, value 46919. -/
theorem cell13_meet : iter 121 36325584658 = iter 121 326930261921 := by
  decide +kernel
/-- Cell 14 at j = 3849: u = 11427 + 3849*32768 = 126135459, B = 72654024466, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 72654024466 = 1 ∧ iter 209 653886220193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72654024466 ↔ P 653886220193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 172800983. -/
theorem cell14_meet : iter 42 72654024466 = iter 42 653886220193 := by
  decide +kernel
/-- Cell 16 at j = 3849: u = 27811 + 3849*131072 = 504523939, B = 290605788946, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 290605788946 = 1 ∧ iter 195 2615452100513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290605788946 ↔ P 2615452100513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 111, value 58583. -/
theorem cell16_meet : iter 111 290605788946 = iter 111 2615452100513 := by
  decide +kernel
/-- Cell 17 at j = 3849: u = 224419 + 3849*262144 = 1009216675, B = 581308804882, arrivals 155/128. -/
theorem cell17_arrivals :
    iter 155 581308804882 = 1 ∧ iter 128 5231779243937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581308804882 ↔ P 5231779243937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 581308804882 ≠ iter k 5231779243937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3849: u = 93347 + 3849*524288 = 2018077859, B = 1162412846866, arrivals 175/145. -/
theorem cell18_arrivals :
    iter 175 1162412846866 = 1 ∧ iter 145 10461715621793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1162412846866 ↔ P 10461715621793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1162412846866 = iter 174 10461715621793 := by
  decide +kernel
/-- Cell 28 at j = 3849: u = 409824419 + 3849*452984832 = 1743948442787, B = 1004514303045394, arrivals 226/202. -/
theorem cell28_arrivals :
    iter 226 1004514303045394 = 1 ∧ iter 202 9040628727408545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004514303045394 ↔ P 9040628727408545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 1004514303045394 = iter 225 9040628727408545 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3849: [1, 3, 4, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8868754 ≠ iter k 79818785 ∧
    iter k 35478802 ≠ iter k 319309217 ∧
    iter k 70955794 ≠ iter k 638602145 ∧
    iter k 581308804882 ≠ iter k 5231779243937 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3849
