set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3776.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3776, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3776 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3776.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3776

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










/-- Cell 0 at j = 3776: u = 0 + 3776*2 = 7552, B = 4350034, arrivals 100/279. -/
theorem cell0_arrivals :
    iter 100 4350034 = 1 ∧ iter 279 39150305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4350034 ↔ P 39150305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4350034 ≠ iter k 39150305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3776: u = 1 + 3776*4 = 15105, B = 8700562, arrivals 66/123. -/
theorem cell1_arrivals :
    iter 66 8700562 = 1 ∧ iter 123 78305057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8700562 ↔ P 78305057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8700562 ≠ iter k 78305057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3776: u = 7 + 3776*8 = 30215, B = 17403922, arrivals 86/140. -/
theorem cell2_arrivals :
    iter 86 17403922 = 1 ∧ iter 140 156635297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17403922 ↔ P 156635297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 17403922 = iter 139 156635297 := by
  decide +kernel
/-- Cell 3 at j = 3776: u = 11 + 3776*16 = 60427, B = 34806034, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 34806034 = 1 ∧ iter 133 313254305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34806034 ↔ P 313254305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 6615170. -/
theorem cell3_meet : iter 23 34806034 = iter 23 313254305 := by
  decide +kernel
/-- Cell 4 at j = 3776: u = 19 + 3776*32 = 120851, B = 69610258, arrivals 104/123. -/
theorem cell4_arrivals :
    iter 104 69610258 = 1 ∧ iter 123 626492321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69610258 ↔ P 626492321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 69610258 ≠ iter k 626492321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3776: u = 3 + 3776*64 = 241667, B = 139200274, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 139200274 = 1 ∧ iter 135 1252802465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139200274 ↔ P 1252802465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 15677714. -/
theorem cell5_meet : iter 19 139200274 = iter 19 1252802465 := by
  decide +kernel
/-- Cell 6 at j = 3776: u = 99 + 3776*128 = 483427, B = 278454034, arrivals 182/125. -/
theorem cell6_arrivals :
    iter 182 278454034 = 1 ∧ iter 125 2506086305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278454034 ↔ P 2506086305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 278454034 ≠ iter k 2506086305 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3776: u = 35 + 3776*256 = 966691, B = 556814098, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 556814098 = 1 ∧ iter 164 5011326881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556814098 ↔ P 5011326881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55744283. -/
theorem cell7_meet : iter 16 556814098 = iter 16 5011326881 := by
  decide +kernel
/-- Cell 8 at j = 3776: u = 419 + 3776*512 = 1933731, B = 1113829138, arrivals 146/146. -/
theorem cell8_arrivals :
    iter 146 1113829138 = 1 ∧ iter 146 10024462241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113829138 ↔ P 10024462241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 83631512. -/
theorem cell8_meet : iter 18 1113829138 = iter 18 10024462241 := by
  decide +kernel
/-- Cell 9 at j = 3776: u = 675 + 3776*1024 = 3867299, B = 2227564306, arrivals 139/128. -/
theorem cell9_arrivals :
    iter 139 2227564306 = 1 ∧ iter 128 20048078753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2227564306 ↔ P 20048078753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2227564306 ≠ iter k 20048078753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3776: u = 163 + 3776*2048 = 7733411, B = 4454444818, arrivals 91/140. -/
theorem cell10_arrivals :
    iter 91 4454444818 = 1 ∧ iter 140 40090003361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4454444818 ↔ P 40090003361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4454444818 ≠ iter k 40090003361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3776: u = 1187 + 3776*4096 = 15467683, B = 8909385490, arrivals 111/206. -/
theorem cell11_arrivals :
    iter 111 8909385490 = 1 ∧ iter 206 80184469409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8909385490 ↔ P 80184469409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8909385490 ≠ iter k 80184469409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3776: u = 7331 + 3776*8192 = 30940323, B = 17821626130, arrivals 150/207. -/
theorem cell12_arrivals :
    iter 150 17821626130 = 1 ∧ iter 207 160394635169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17821626130 ↔ P 160394635169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17821626130 ≠ iter k 160394635169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3776: u = 3235 + 3776*16384 = 61869219, B = 35636670226, arrivals 135/170. -/
theorem cell13_arrivals :
    iter 135 35636670226 = 1 ∧ iter 170 320730032033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35636670226 ↔ P 320730032033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35636670226 ≠ iter k 320730032033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3776: u = 11427 + 3776*32768 = 123743395, B = 71276195602, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 71276195602 = 1 ∧ iter 114 641485760417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71276195602 ↔ P 641485760417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 57, value 419051. -/
theorem cell14_meet : iter 57 71276195602 = iter 57 641485760417 := by
  decide +kernel
/-- Cell 16 at j = 3776: u = 27811 + 3776*131072 = 494955683, B = 285094473490, arrivals 138/200. -/
theorem cell16_arrivals :
    iter 138 285094473490 = 1 ∧ iter 200 2565850261409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285094473490 ↔ P 2565850261409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 199, value 2. -/
theorem cell16_meet : iter 199 285094473490 = iter 199 2565850261409 := by
  decide +kernel
/-- Cell 17 at j = 3776: u = 224419 + 3776*262144 = 990080163, B = 570286173970, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 570286173970 = 1 ∧ iter 174 5132575565729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570286173970 ↔ P 5132575565729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 321873851. -/
theorem cell17_meet : iter 52 570286173970 = iter 52 5132575565729 := by
  decide +kernel
/-- Cell 18 at j = 3776: u = 93347 + 3776*524288 = 1979804835, B = 1140367585042, arrivals 140/183. -/
theorem cell18_arrivals :
    iter 140 1140367585042 = 1 ∧ iter 183 10263308265377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140367585042 ↔ P 10263308265377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1140367585042 ≠ iter k 10263308265377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3776: u = 409824419 + 3776*452984832 = 1710880550051, B = 985467196829458, arrivals 199/169. -/
theorem cell28_arrivals :
    iter 199 985467196829458 = 1 ∧ iter 169 8869204771465121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985467196829458 ↔ P 8869204771465121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 198, value 2. -/
theorem cell28_meet : iter 198 985467196829458 = iter 198 8869204771465121 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3776: [0, 1, 4, 6, 9, 10, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4350034 ≠ iter k 39150305 ∧
    iter k 8700562 ≠ iter k 78305057 ∧
    iter k 69610258 ≠ iter k 626492321 ∧
    iter k 278454034 ≠ iter k 2506086305 ∧
    iter k 2227564306 ≠ iter k 20048078753 ∧
    iter k 4454444818 ≠ iter k 40090003361 ∧
    iter k 8909385490 ≠ iter k 80184469409 ∧
    iter k 17821626130 ≠ iter k 160394635169 ∧
    iter k 35636670226 ≠ iter k 320730032033 ∧
    iter k 1140367585042 ≠ iter k 10263308265377 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3776
