set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2607.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2607, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2607 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2607.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2607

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










/-- Cell 0 at j = 2607: u = 0 + 2607*2 = 5214, B = 3003346, arrivals 166/166. -/
theorem cell0_arrivals :
    iter 166 3003346 = 1 ∧ iter 166 27030113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3003346 ↔ P 27030113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 42860. -/
theorem cell0_meet : iter 41 3003346 = iter 41 27030113 := by
  decide +kernel
/-- Cell 1 at j = 2607: u = 1 + 2607*4 = 10429, B = 6007186, arrivals 78/110. -/
theorem cell1_arrivals :
    iter 78 6007186 = 1 ∧ iter 110 54064673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6007186 ↔ P 54064673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6007186 = iter 109 54064673 := by
  decide +kernel
/-- Cell 2 at j = 2607: u = 7 + 2607*8 = 20863, B = 12017170, arrivals 168/260. -/
theorem cell2_arrivals :
    iter 168 12017170 = 1 ∧ iter 260 108154529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12017170 ↔ P 108154529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 259, value 2. -/
theorem cell2_meet : iter 259 12017170 = iter 259 108154529 := by
  decide +kernel
/-- Cell 3 at j = 2607: u = 11 + 2607*16 = 41723, B = 24032530, arrivals 96/169. -/
theorem cell3_arrivals :
    iter 96 24032530 = 1 ∧ iter 169 216292769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24032530 ↔ P 216292769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24032530 ≠ iter k 216292769 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2607: u = 19 + 2607*32 = 83443, B = 48063250, arrivals 113/132. -/
theorem cell4_arrivals :
    iter 113 48063250 = 1 ∧ iter 132 432569249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48063250 ↔ P 432569249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48063250 ≠ iter k 432569249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2607: u = 3 + 2607*64 = 166851, B = 96106258, arrivals 163/82. -/
theorem cell5_arrivals :
    iter 163 96106258 = 1 ∧ iter 82 864956321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96106258 ↔ P 864956321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96106258 ≠ iter k 864956321 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2607: u = 99 + 2607*128 = 333795, B = 192266002, arrivals 172/134. -/
theorem cell6_arrivals :
    iter 172 192266002 = 1 ∧ iter 134 1730394017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192266002 ↔ P 1730394017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 192266002 = iter 171 1730394017 := by
  decide +kernel
/-- Cell 7 at j = 2607: u = 35 + 2607*256 = 667427, B = 384438034, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 384438034 = 1 ∧ iter 116 3459942305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384438034 ↔ P 3459942305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 86596229. -/
theorem cell7_meet : iter 18 384438034 = iter 18 3459942305 := by
  decide +kernel
/-- Cell 8 at j = 2607: u = 419 + 2607*512 = 1335203, B = 769077010, arrivals 136/201. -/
theorem cell8_arrivals :
    iter 136 769077010 = 1 ∧ iter 201 6921693089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769077010 ↔ P 6921693089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 769077010 ≠ iter k 6921693089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2607: u = 675 + 2607*1024 = 2670243, B = 1538060050, arrivals 118/156. -/
theorem cell9_arrivals :
    iter 118 1538060050 = 1 ∧ iter 156 13842540449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1538060050 ↔ P 13842540449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1538060050 = iter 155 13842540449 := by
  decide +kernel
/-- Cell 10 at j = 2607: u = 163 + 2607*2048 = 5339299, B = 3075436306, arrivals 138/187. -/
theorem cell10_arrivals :
    iter 138 3075436306 = 1 ∧ iter 187 27678926753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3075436306 ↔ P 27678926753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3075436306 ≠ iter k 27678926753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2607: u = 1187 + 2607*4096 = 10679459, B = 6151368466, arrivals 104/104. -/
theorem cell11_arrivals :
    iter 104 6151368466 = 1 ∧ iter 104 55362316193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6151368466 ↔ P 55362316193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 57, value 8788196. -/
theorem cell11_meet : iter 57 6151368466 = iter 57 55362316193 := by
  decide +kernel
/-- Cell 12 at j = 2607: u = 7331 + 2607*8192 = 21363875, B = 12305592082, arrivals 235/159. -/
theorem cell12_arrivals :
    iter 235 12305592082 = 1 ∧ iter 159 110750328737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12305592082 ↔ P 110750328737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 234, value 2. -/
theorem cell12_meet : iter 234 12305592082 = iter 234 110750328737 := by
  decide +kernel
/-- Cell 13 at j = 2607: u = 3235 + 2607*16384 = 42716323, B = 24604602130, arrivals 160/190. -/
theorem cell13_arrivals :
    iter 160 24604602130 = 1 ∧ iter 190 221441419169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24604602130 ↔ P 221441419169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 189, value 2. -/
theorem cell13_meet : iter 189 24604602130 = iter 189 221441419169 := by
  decide +kernel
/-- Cell 14 at j = 2607: u = 11427 + 2607*32768 = 85437603, B = 49212059410, arrivals 123/191. -/
theorem cell14_arrivals :
    iter 123 49212059410 = 1 ∧ iter 191 442908534689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49212059410 ↔ P 442908534689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 190, value 2. -/
theorem cell14_meet : iter 190 49212059410 = iter 190 442908534689 := by
  decide +kernel
/-- Cell 16 at j = 2607: u = 27811 + 2607*131072 = 341732515, B = 196837928722, arrivals 125/285. -/
theorem cell16_arrivals :
    iter 125 196837928722 = 1 ∧ iter 285 1771541358497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196837928722 ↔ P 1771541358497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 284, value 2. -/
theorem cell16_meet : iter 284 196837928722 = iter 284 1771541358497 := by
  decide +kernel
/-- Cell 17 at j = 2607: u = 224419 + 2607*262144 = 683633827, B = 393773084434, arrivals 183/202. -/
theorem cell17_arrivals :
    iter 183 393773084434 = 1 ∧ iter 202 3543957759905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 393773084434 ↔ P 3543957759905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 393773084434 ≠ iter k 3543957759905 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2607: u = 93347 + 2607*524288 = 1366912163, B = 787341405970, arrivals 111/222. -/
theorem cell18_arrivals :
    iter 111 787341405970 = 1 ∧ iter 222 7086072653729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787341405970 ↔ P 7086072653729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 787341405970 ≠ iter k 7086072653729 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2607: u = 409824419 + 2607*452984832 = 1181341281443, B = 680452578111250, arrivals 246/246. -/
theorem cell28_arrivals :
    iter 246 680452578111250 = 1 ∧ iter 246 6124073203001249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680452578111250 ↔ P 6124073203001249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 119881074422. -/
theorem cell28_meet : iter 41 680452578111250 = iter 41 6124073203001249 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2607: [3, 4, 5, 8, 10, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 24032530 ≠ iter k 216292769 ∧
    iter k 48063250 ≠ iter k 432569249 ∧
    iter k 96106258 ≠ iter k 864956321 ∧
    iter k 769077010 ≠ iter k 6921693089 ∧
    iter k 3075436306 ≠ iter k 27678926753 ∧
    iter k 393773084434 ≠ iter k 3543957759905 ∧
    iter k 787341405970 ≠ iter k 7086072653729 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2607
