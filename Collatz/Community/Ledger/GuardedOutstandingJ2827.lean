set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2827.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2827, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2827 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2827.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2827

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










/-- Cell 0 at j = 2827: u = 0 + 2827*2 = 5654, B = 3256786, arrivals 79/79. -/
theorem cell0_arrivals :
    iter 79 3256786 = 1 ∧ iter 79 29311073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3256786 ↔ P 29311073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 57, value 173. -/
theorem cell0_meet : iter 57 3256786 = iter 57 29311073 := by
  decide +kernel
/-- Cell 1 at j = 2827: u = 1 + 2827*4 = 11309, B = 6514066, arrivals 72/148. -/
theorem cell1_arrivals :
    iter 72 6514066 = 1 ∧ iter 148 58626593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6514066 ↔ P 58626593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 147, value 2. -/
theorem cell1_meet : iter 147 6514066 = iter 147 58626593 := by
  decide +kernel
/-- Cell 2 at j = 2827: u = 7 + 2827*8 = 22623, B = 13030930, arrivals 119/149. -/
theorem cell2_arrivals :
    iter 119 13030930 = 1 ∧ iter 149 117278369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13030930 ↔ P 117278369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 13030930 = iter 148 117278369 := by
  decide +kernel
/-- Cell 3 at j = 2827: u = 11 + 2827*16 = 45243, B = 26060050, arrivals 120/177. -/
theorem cell3_arrivals :
    iter 120 26060050 = 1 ∧ iter 177 234540449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26060050 ↔ P 234540449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26060050 ≠ iter k 234540449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2827: u = 19 + 2827*32 = 90483, B = 52118290, arrivals 75/167. -/
theorem cell4_arrivals :
    iter 75 52118290 = 1 ∧ iter 167 469064609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52118290 ↔ P 469064609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 166, value 2. -/
theorem cell4_meet : iter 166 52118290 = iter 166 469064609 := by
  decide +kernel
/-- Cell 5 at j = 2827: u = 3 + 2827*64 = 180931, B = 104216338, arrivals 141/106. -/
theorem cell5_arrivals :
    iter 141 104216338 = 1 ∧ iter 106 937947041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104216338 ↔ P 937947041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 104216338 ≠ iter k 937947041 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2827: u = 99 + 2827*128 = 361955, B = 208486162, arrivals 226/180. -/
theorem cell6_arrivals :
    iter 226 208486162 = 1 ∧ iter 180 1876375457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208486162 ↔ P 1876375457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 208486162 = iter 225 1876375457 := by
  decide +kernel
/-- Cell 7 at j = 2827: u = 35 + 2827*256 = 723747, B = 416878354, arrivals 208/265. -/
theorem cell7_arrivals :
    iter 208 416878354 = 1 ∧ iter 265 3751905185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416878354 ↔ P 3751905185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 416878354 ≠ iter k 3751905185 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2827: u = 419 + 2827*512 = 1447843, B = 833957650, arrivals 163/144. -/
theorem cell8_arrivals :
    iter 163 833957650 = 1 ∧ iter 144 7505618849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 833957650 ↔ P 7505618849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 833957650 ≠ iter k 7505618849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2827: u = 675 + 2827*1024 = 2895523, B = 1667821330, arrivals 229/126. -/
theorem cell9_arrivals :
    iter 229 1667821330 = 1 ∧ iter 126 15010391969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1667821330 ↔ P 15010391969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1667821330 ≠ iter k 15010391969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2827: u = 163 + 2827*2048 = 5789859, B = 3334958866, arrivals 111/111. -/
theorem cell10_arrivals :
    iter 111 3334958866 = 1 ∧ iter 111 30014629793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3334958866 ↔ P 30014629793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 8923385. -/
theorem cell10_meet : iter 45 3334958866 = iter 45 30014629793 := by
  decide +kernel
/-- Cell 11 at j = 2827: u = 1187 + 2827*4096 = 11580579, B = 6670413586, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 6670413586 = 1 ∧ iter 128 60033722273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6670413586 ↔ P 60033722273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 25070573. -/
theorem cell11_meet : iter 35 6670413586 = iter 35 60033722273 := by
  decide +kernel
/-- Cell 12 at j = 2827: u = 7331 + 2827*8192 = 23166115, B = 13343682322, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 13343682322 = 1 ∧ iter 159 120093140897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13343682322 ↔ P 120093140897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 30, value 59439260. -/
theorem cell12_meet : iter 30 13343682322 = iter 30 120093140897 := by
  decide +kernel
/-- Cell 13 at j = 2827: u = 3235 + 2827*16384 = 46320803, B = 26680782610, arrivals 130/187. -/
theorem cell13_arrivals :
    iter 130 26680782610 = 1 ∧ iter 187 240127043489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26680782610 ↔ P 240127043489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26680782610 ≠ iter k 240127043489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2827: u = 11427 + 2827*32768 = 92646563, B = 53364420370, arrivals 180/131. -/
theorem cell14_arrivals :
    iter 180 53364420370 = 1 ∧ iter 131 480279783329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53364420370 ↔ P 480279783329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53364420370 ≠ iter k 480279783329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2827: u = 27811 + 2827*131072 = 370568355, B = 213447372562, arrivals 171/217. -/
theorem cell16_arrivals :
    iter 171 213447372562 = 1 ∧ iter 217 1921026353057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213447372562 ↔ P 1921026353057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 216, value 2. -/
theorem cell16_meet : iter 216 213447372562 = iter 216 1921026353057 := by
  decide +kernel
/-- Cell 17 at j = 2827: u = 224419 + 2827*262144 = 741305507, B = 426991972114, arrivals 191/359. -/
theorem cell17_arrivals :
    iter 191 426991972114 = 1 ∧ iter 359 3842927749025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426991972114 ↔ P 3842927749025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 358, value 2. -/
theorem cell17_meet : iter 358 426991972114 = iter 358 3842927749025 := by
  decide +kernel
/-- Cell 18 at j = 2827: u = 93347 + 2827*524288 = 1482255523, B = 853779181330, arrivals 303/276. -/
theorem cell18_arrivals :
    iter 303 853779181330 = 1 ∧ iter 276 7684012631969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853779181330 ↔ P 7684012631969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 853779181330 ≠ iter k 7684012631969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2827: u = 409824419 + 2827*452984832 = 1280997944483, B = 737854816022290, arrivals 224/411. -/
theorem cell28_arrivals :
    iter 224 737854816022290 = 1 ∧ iter 411 6640693344200609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737854816022290 ↔ P 6640693344200609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 737854816022290 ≠ iter k 6640693344200609 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2827: [3, 5, 7, 8, 9, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 26060050 ≠ iter k 234540449 ∧
    iter k 104216338 ≠ iter k 937947041 ∧
    iter k 416878354 ≠ iter k 3751905185 ∧
    iter k 833957650 ≠ iter k 7505618849 ∧
    iter k 1667821330 ≠ iter k 15010391969 ∧
    iter k 26680782610 ≠ iter k 240127043489 ∧
    iter k 53364420370 ≠ iter k 480279783329 ∧
    iter k 853779181330 ≠ iter k 7684012631969 ∧
    iter k 737854816022290 ≠ iter k 6640693344200609 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2827
