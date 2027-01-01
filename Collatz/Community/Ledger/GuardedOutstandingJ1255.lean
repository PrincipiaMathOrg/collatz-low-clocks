set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1255.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1255, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1255 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1255.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1255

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










/-- Cell 0 at j = 1255: u = 0 + 1255*2 = 2510, B = 1445842, arrivals 138/157. -/
theorem cell0_arrivals :
    iter 138 1445842 = 1 ∧ iter 157 13012577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1445842 ↔ P 13012577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1445842 ≠ iter k 13012577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1255: u = 1 + 1255*4 = 5021, B = 2892178, arrivals 50/112. -/
theorem cell1_arrivals :
    iter 50 2892178 = 1 ∧ iter 112 26029601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2892178 ↔ P 26029601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2892178 = iter 111 26029601 := by
  decide +kernel
/-- Cell 2 at j = 1255: u = 7 + 1255*8 = 10047, B = 5787154, arrivals 113/148. -/
theorem cell2_arrivals :
    iter 113 5787154 = 1 ∧ iter 148 52084385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5787154 ↔ P 52084385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5787154 ≠ iter k 52084385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1255: u = 11 + 1255*16 = 20091, B = 11572498, arrivals 122/149. -/
theorem cell3_arrivals :
    iter 122 11572498 = 1 ∧ iter 149 104152481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11572498 ↔ P 104152481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11572498 ≠ iter k 104152481 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1255: u = 19 + 1255*32 = 40179, B = 23143186, arrivals 142/85. -/
theorem cell4_arrivals :
    iter 142 23143186 = 1 ∧ iter 85 208288673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23143186 ↔ P 208288673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23143186 ≠ iter k 208288673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1255: u = 3 + 1255*64 = 80323, B = 46266130, arrivals 143/124. -/
theorem cell5_arrivals :
    iter 143 46266130 = 1 ∧ iter 124 416395169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46266130 ↔ P 416395169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46266130 ≠ iter k 416395169 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1255: u = 99 + 1255*128 = 160739, B = 92585746, arrivals 125/87. -/
theorem cell6_arrivals :
    iter 125 92585746 = 1 ∧ iter 87 833271713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92585746 ↔ P 833271713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 92585746 = iter 124 833271713 := by
  decide +kernel
/-- Cell 7 at j = 1255: u = 35 + 1255*256 = 321315, B = 185077522, arrivals 118/164. -/
theorem cell7_arrivals :
    iter 118 185077522 = 1 ∧ iter 164 1665697697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185077522 ↔ P 1665697697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 163, value 2. -/
theorem cell7_meet : iter 163 185077522 = iter 163 1665697697 := by
  decide +kernel
/-- Cell 8 at j = 1255: u = 419 + 1255*512 = 642979, B = 370355986, arrivals 89/154. -/
theorem cell8_arrivals :
    iter 89 370355986 = 1 ∧ iter 154 3333203873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370355986 ↔ P 3333203873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 370355986 ≠ iter k 3333203873 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1255: u = 675 + 1255*1024 = 1285795, B = 740618002, arrivals 166/128. -/
theorem cell9_arrivals :
    iter 166 740618002 = 1 ∧ iter 128 6665562017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 740618002 ↔ P 6665562017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 165, value 2. -/
theorem cell9_meet : iter 165 740618002 = iter 165 6665562017 := by
  decide +kernel
/-- Cell 10 at j = 1255: u = 163 + 1255*2048 = 2570403, B = 1480552210, arrivals 167/251. -/
theorem cell10_arrivals :
    iter 167 1480552210 = 1 ∧ iter 251 13324969889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1480552210 ↔ P 13324969889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 250, value 2. -/
theorem cell10_meet : iter 250 1480552210 = iter 250 13324969889 := by
  decide +kernel
/-- Cell 11 at j = 1255: u = 1187 + 1255*4096 = 5141667, B = 2961600274, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 2961600274 = 1 ∧ iter 195 26654402465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2961600274 ↔ P 26654402465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 3012191. -/
theorem cell11_meet : iter 67 2961600274 = iter 67 26654402465 := by
  decide +kernel
/-- Cell 12 at j = 1255: u = 7331 + 1255*8192 = 10288291, B = 5926055698, arrivals 96/131. -/
theorem cell12_arrivals :
    iter 96 5926055698 = 1 ∧ iter 131 53334501281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5926055698 ↔ P 53334501281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5926055698 ≠ iter k 53334501281 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1255: u = 3235 + 1255*16384 = 20565155, B = 11845529362, arrivals 170/170. -/
theorem cell13_arrivals :
    iter 170 11845529362 = 1 ∧ iter 170 106609764257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11845529362 ↔ P 106609764257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 20. -/
theorem cell13_meet : iter 164 11845529362 = iter 164 106609764257 := by
  decide +kernel
/-- Cell 14 at j = 1255: u = 11427 + 1255*32768 = 41135267, B = 23693913874, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 23693913874 = 1 ∧ iter 190 213245224865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23693913874 ↔ P 213245224865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 342736004. -/
theorem cell14_meet : iter 60 23693913874 = iter 60 213245224865 := by
  decide +kernel
/-- Cell 16 at j = 1255: u = 27811 + 1255*131072 = 164523171, B = 94765346578, arrivals 135/173. -/
theorem cell16_arrivals :
    iter 135 94765346578 = 1 ∧ iter 173 852888119201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94765346578 ↔ P 852888119201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2. -/
theorem cell16_meet : iter 172 94765346578 = iter 172 852888119201 := by
  decide +kernel
/-- Cell 17 at j = 1255: u = 224419 + 1255*262144 = 329215139, B = 189627920146, arrivals 155/239. -/
theorem cell17_arrivals :
    iter 155 189627920146 = 1 ∧ iter 239 1706651281313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189627920146 ↔ P 1706651281313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 189627920146 = iter 238 1706651281313 := by
  decide +kernel
/-- Cell 18 at j = 1255: u = 93347 + 1255*524288 = 658074787, B = 379051077394, arrivals 99/175. -/
theorem cell18_arrivals :
    iter 99 379051077394 = 1 ∧ iter 175 3411459696545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379051077394 ↔ P 3411459696545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 379051077394 = iter 174 3411459696545 := by
  decide +kernel
/-- Cell 28 at j = 1255: u = 409824419 + 1255*452984832 = 568905788579, B = 327689734221586, arrivals 188/207. -/
theorem cell28_arrivals :
    iter 188 327689734221586 = 1 ∧ iter 207 2949207607994273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327689734221586 ↔ P 2949207607994273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 327689734221586 ≠ iter k 2949207607994273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1255: [0, 2, 3, 4, 5, 8, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1445842 ≠ iter k 13012577 ∧
    iter k 5787154 ≠ iter k 52084385 ∧
    iter k 11572498 ≠ iter k 104152481 ∧
    iter k 23143186 ≠ iter k 208288673 ∧
    iter k 46266130 ≠ iter k 416395169 ∧
    iter k 370355986 ≠ iter k 3333203873 ∧
    iter k 5926055698 ≠ iter k 53334501281 ∧
    iter k 327689734221586 ≠ iter k 2949207607994273 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1255
