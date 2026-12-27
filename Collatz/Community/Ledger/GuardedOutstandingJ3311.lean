set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3311.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3311, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3311 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3311.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3311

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










/-- Cell 0 at j = 3311: u = 0 + 3311*2 = 6622, B = 3814354, arrivals 114/133. -/
theorem cell0_arrivals :
    iter 114 3814354 = 1 ∧ iter 133 34329185 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3814354 ↔ P 34329185 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3814354 ≠ iter k 34329185 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3311: u = 1 + 3311*4 = 13245, B = 7629202, arrivals 88/161. -/
theorem cell1_arrivals :
    iter 88 7629202 = 1 ∧ iter 161 68662817 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7629202 ↔ P 68662817 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7629202 ≠ iter k 68662817 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3311: u = 7 + 3311*8 = 26495, B = 15261202, arrivals 105/143. -/
theorem cell2_arrivals :
    iter 105 15261202 = 1 ∧ iter 143 137350817 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15261202 ↔ P 137350817 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 15261202 = iter 142 137350817 := by
  decide +kernel
/-- Cell 3 at j = 3311: u = 11 + 3311*16 = 52987, B = 30520594, arrivals 106/125. -/
theorem cell3_arrivals :
    iter 106 30520594 = 1 ∧ iter 125 274685345 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30520594 ↔ P 274685345 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30520594 ≠ iter k 274685345 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3311: u = 19 + 3311*32 = 105971, B = 61039378, arrivals 156/145. -/
theorem cell4_arrivals :
    iter 156 61039378 = 1 ∧ iter 145 549354401 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61039378 ↔ P 549354401 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61039378 ≠ iter k 549354401 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3311: u = 3 + 3311*64 = 211907, B = 122058514, arrivals 165/222. -/
theorem cell5_arrivals :
    iter 165 122058514 = 1 ∧ iter 222 1098526625 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122058514 ↔ P 1098526625 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122058514 ≠ iter k 1098526625 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3311: u = 99 + 3311*128 = 423907, B = 244170514, arrivals 204/128. -/
theorem cell6_arrivals :
    iter 204 244170514 = 1 ∧ iter 128 2197534625 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244170514 ↔ P 2197534625 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 203, value 2. -/
theorem cell6_meet : iter 203 244170514 = iter 203 2197534625 := by
  decide +kernel
/-- Cell 7 at j = 3311: u = 35 + 3311*256 = 847651, B = 488247058, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 488247058 = 1 ∧ iter 159 4394223521 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 488247058 ↔ P 4394223521 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 109979633. -/
theorem cell7_meet : iter 18 488247058 = iter 18 4394223521 := by
  decide +kernel
/-- Cell 8 at j = 3311: u = 419 + 3311*512 = 1695651, B = 976695058, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 976695058 = 1 ∧ iter 152 8790255521 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976695058 ↔ P 8790255521 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 72, value 2514503. -/
theorem cell8_meet : iter 72 976695058 = iter 72 8790255521 := by
  decide +kernel
/-- Cell 9 at j = 3311: u = 675 + 3311*1024 = 3391139, B = 1953296146, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 1953296146 = 1 ∧ iter 150 17579665313 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1953296146 ↔ P 17579665313 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 51, value 244991. -/
theorem cell9_meet : iter 51 1953296146 = iter 51 17579665313 := by
  decide +kernel
/-- Cell 10 at j = 3311: u = 163 + 3311*2048 = 6781091, B = 3905908498, arrivals 113/113. -/
theorem cell10_arrivals :
    iter 113 3905908498 = 1 ∧ iter 113 35153176481 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3905908498 ↔ P 35153176481 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 62, value 19379. -/
theorem cell10_meet : iter 62 3905908498 = iter 62 35153176481 := by
  decide +kernel
/-- Cell 11 at j = 3311: u = 1187 + 3311*4096 = 13563043, B = 7812312850, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 7812312850 = 1 ∧ iter 114 70310815649 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7812312850 ↔ P 70310815649 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 52, value 489926. -/
theorem cell11_meet : iter 52 7812312850 = iter 52 70310815649 := by
  decide +kernel
/-- Cell 12 at j = 3311: u = 7331 + 3311*8192 = 27131043, B = 15627480850, arrivals 115/172. -/
theorem cell12_arrivals :
    iter 115 15627480850 = 1 ∧ iter 172 140647327649 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15627480850 ↔ P 140647327649 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15627480850 ≠ iter k 140647327649 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3311: u = 3235 + 3311*16384 = 54250659, B = 31248379666, arrivals 146/146. -/
theorem cell13_arrivals :
    iter 146 31248379666 = 1 ∧ iter 146 281235416993 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31248379666 ↔ P 281235416993 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 58723103. -/
theorem cell13_meet : iter 36 31248379666 = iter 36 281235416993 := by
  decide +kernel
/-- Cell 14 at j = 3311: u = 11427 + 3311*32768 = 108506275, B = 62499614482, arrivals 155/231. -/
theorem cell14_arrivals :
    iter 155 62499614482 = 1 ∧ iter 231 562496530337 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62499614482 ↔ P 562496530337 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 62499614482 = iter 230 562496530337 := by
  decide +kernel
/-- Cell 16 at j = 3311: u = 27811 + 3311*131072 = 434007203, B = 249988149010, arrivals 149/176. -/
theorem cell16_arrivals :
    iter 149 249988149010 = 1 ∧ iter 176 2249893341089 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249988149010 ↔ P 2249893341089 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 249988149010 ≠ iter k 2249893341089 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3311: u = 224419 + 3311*262144 = 868183203, B = 500073525010, arrivals 169/215. -/
theorem cell17_arrivals :
    iter 169 500073525010 = 1 ∧ iter 215 4500661725089 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500073525010 ↔ P 4500661725089 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 214, value 2. -/
theorem cell17_meet : iter 214 500073525010 = iter 214 4500661725089 := by
  decide +kernel
/-- Cell 18 at j = 3311: u = 93347 + 3311*524288 = 1736010915, B = 999942287122, arrivals 162/178. -/
theorem cell18_arrivals :
    iter 162 999942287122 = 1 ∧ iter 178 8999480584097 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999942287122 ↔ P 8999480584097 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 999942287122 = iter 177 8999480584097 := by
  decide +kernel
/-- Cell 28 at j = 3311: u = 409824419 + 3311*452984832 = 1500242603171, B = 864139739426578, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 864139739426578 = 1 ∧ iter 248 7777257654839201 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864139739426578 ↔ P 7777257654839201 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 1101107360. -/
theorem cell28_meet : iter 102 864139739426578 = iter 102 7777257654839201 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3311: [0, 1, 3, 4, 5, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3814354 ≠ iter k 34329185 ∧
    iter k 7629202 ≠ iter k 68662817 ∧
    iter k 30520594 ≠ iter k 274685345 ∧
    iter k 61039378 ≠ iter k 549354401 ∧
    iter k 122058514 ≠ iter k 1098526625 ∧
    iter k 15627480850 ≠ iter k 140647327649 ∧
    iter k 249988149010 ≠ iter k 2249893341089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3311
