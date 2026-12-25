set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1959.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1959, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1959 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1959.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1959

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










/-- Cell 0 at j = 1959: u = 0 + 1959*2 = 3918, B = 2256850, arrivals 107/99. -/
theorem cell0_arrivals :
    iter 107 2256850 = 1 ∧ iter 99 20311649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2256850 ↔ P 20311649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 106, value 2. -/
theorem cell0_meet : iter 106 2256850 = iter 106 20311649 := by
  decide +kernel
/-- Cell 1 at j = 1959: u = 1 + 1959*4 = 7837, B = 4514194, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4514194 = 1 ∧ iter 92 40627745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4514194 ↔ P 40627745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 63, value 911. -/
theorem cell1_meet : iter 63 4514194 = iter 63 40627745 := by
  decide +kernel
/-- Cell 2 at j = 1959: u = 7 + 1959*8 = 15679, B = 9031186, arrivals 93/109. -/
theorem cell2_arrivals :
    iter 93 9031186 = 1 ∧ iter 109 81280673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9031186 ↔ P 81280673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 9031186 = iter 108 81280673 := by
  decide +kernel
/-- Cell 3 at j = 1959: u = 11 + 1959*16 = 31355, B = 18060562, arrivals 110/186. -/
theorem cell3_arrivals :
    iter 110 18060562 = 1 ∧ iter 186 162545057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18060562 ↔ P 162545057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 18060562 = iter 185 162545057 := by
  decide +kernel
/-- Cell 4 at j = 1959: u = 19 + 1959*32 = 62707, B = 36119314, arrivals 95/79. -/
theorem cell4_arrivals :
    iter 95 36119314 = 1 ∧ iter 79 325073825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36119314 ↔ P 325073825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 94, value 2. -/
theorem cell4_meet : iter 94 36119314 = iter 94 325073825 := by
  decide +kernel
/-- Cell 5 at j = 1959: u = 3 + 1959*64 = 125379, B = 72218386, arrivals 207/80. -/
theorem cell5_arrivals :
    iter 207 72218386 = 1 ∧ iter 80 649965473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72218386 ↔ P 649965473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 72218386 ≠ iter k 649965473 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1959: u = 99 + 1959*128 = 250851, B = 144490258, arrivals 189/97. -/
theorem cell6_arrivals :
    iter 189 144490258 = 1 ∧ iter 97 1300412321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144490258 ↔ P 1300412321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 188, value 2. -/
theorem cell6_meet : iter 188 144490258 = iter 188 1300412321 := by
  decide +kernel
/-- Cell 7 at j = 1959: u = 35 + 1959*256 = 501539, B = 288886546, arrivals 106/114. -/
theorem cell7_arrivals :
    iter 106 288886546 = 1 ∧ iter 114 2599978913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288886546 ↔ P 2599978913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 113, value 2. -/
theorem cell7_meet : iter 113 288886546 = iter 113 2599978913 := by
  decide +kernel
/-- Cell 8 at j = 1959: u = 419 + 1959*512 = 1003427, B = 577974034, arrivals 107/99. -/
theorem cell8_arrivals :
    iter 107 577974034 = 1 ∧ iter 99 5201766305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577974034 ↔ P 5201766305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 106, value 2. -/
theorem cell8_meet : iter 106 577974034 = iter 106 5201766305 := by
  decide +kernel
/-- Cell 9 at j = 1959: u = 675 + 1959*1024 = 2006691, B = 1155854098, arrivals 116/184. -/
theorem cell9_arrivals :
    iter 116 1155854098 = 1 ∧ iter 184 10402686881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155854098 ↔ P 10402686881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 1155854098 = iter 183 10402686881 := by
  decide +kernel
/-- Cell 10 at j = 1959: u = 163 + 1959*2048 = 4012195, B = 2311024402, arrivals 109/117. -/
theorem cell10_arrivals :
    iter 109 2311024402 = 1 ∧ iter 117 20799219617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2311024402 ↔ P 20799219617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 116, value 2. -/
theorem cell10_meet : iter 116 2311024402 = iter 116 20799219617 := by
  decide +kernel
/-- Cell 11 at j = 1959: u = 1187 + 1959*4096 = 8025251, B = 4622544658, arrivals 110/110. -/
theorem cell11_arrivals :
    iter 110 4622544658 = 1 ∧ iter 110 41602901921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4622544658 ↔ P 41602901921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 27454754. -/
theorem cell11_meet : iter 28 4622544658 = iter 28 41602901921 := by
  decide +kernel
/-- Cell 12 at j = 1959: u = 7331 + 1959*8192 = 16055459, B = 9247944466, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 9247944466 = 1 ∧ iter 157 83231500193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9247944466 ↔ P 83231500193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 5498849. -/
theorem cell12_meet : iter 44 9247944466 = iter 44 83231500193 := by
  decide +kernel
/-- Cell 13 at j = 1959: u = 3235 + 1959*16384 = 32099491, B = 18489306898, arrivals 215/215. -/
theorem cell13_arrivals :
    iter 215 18489306898 = 1 ∧ iter 215 166403762081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18489306898 ↔ P 166403762081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 3664595. -/
theorem cell13_meet : iter 44 18489306898 = iter 44 166403762081 := by
  decide +kernel
/-- Cell 14 at j = 1959: u = 11427 + 1959*32768 = 64203939, B = 36981468946, arrivals 197/178. -/
theorem cell14_arrivals :
    iter 197 36981468946 = 1 ∧ iter 178 332833220513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36981468946 ↔ P 332833220513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36981468946 ≠ iter k 332833220513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1959: u = 27811 + 1959*131072 = 256797859, B = 147915566866, arrivals 161/161. -/
theorem cell16_arrivals :
    iter 161 147915566866 = 1 ∧ iter 161 1331240101793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147915566866 ↔ P 1331240101793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 219629324. -/
theorem cell16_meet : iter 30 147915566866 = iter 30 1331240101793 := by
  decide +kernel
/-- Cell 17 at j = 1959: u = 224419 + 1959*262144 = 513764515, B = 295928360722, arrivals 181/116. -/
theorem cell17_arrivals :
    iter 181 295928360722 = 1 ∧ iter 116 2663355246497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295928360722 ↔ P 2663355246497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 295928360722 ≠ iter k 2663355246497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1959: u = 93347 + 1959*524288 = 1027173539, B = 591651958546, arrivals 117/117. -/
theorem cell18_arrivals :
    iter 117 591651958546 = 1 ∧ iter 117 5324867626913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591651958546 ↔ P 5324867626913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 1640. -/
theorem cell18_meet : iter 95 591651958546 = iter 95 5324867626913 := by
  decide +kernel
/-- Cell 28 at j = 1959: u = 409824419 + 1959*452984832 = 887807110307, B = 511376895536914, arrivals 255/168. -/
theorem cell28_arrivals :
    iter 255 511376895536914 = 1 ∧ iter 168 4602392059832225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511376895536914 ↔ P 4602392059832225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 511376895536914 ≠ iter k 4602392059832225 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 1959: [5, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 72218386 ≠ iter k 649965473 ∧
    iter k 36981468946 ≠ iter k 332833220513 ∧
    iter k 295928360722 ≠ iter k 2663355246497 ∧
    iter k 511376895536914 ≠ iter k 4602392059832225 :=
  ⟨cell5_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1959
