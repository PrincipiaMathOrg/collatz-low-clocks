set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2005.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2005, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2005 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2005.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2005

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










/-- Cell 0 at j = 2005: u = 0 + 2005*2 = 4010, B = 2309842, arrivals 145/107. -/
theorem cell0_arrivals :
    iter 145 2309842 = 1 ∧ iter 107 20788577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2309842 ↔ P 20788577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2309842 = iter 144 20788577 := by
  decide +kernel
/-- Cell 1 at j = 2005: u = 1 + 2005*4 = 8021, B = 4620178, arrivals 70/211. -/
theorem cell1_arrivals :
    iter 70 4620178 = 1 ∧ iter 211 41581601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4620178 ↔ P 41581601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4620178 ≠ iter k 41581601 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2005: u = 7 + 2005*8 = 16047, B = 9243154, arrivals 147/109. -/
theorem cell2_arrivals :
    iter 147 9243154 = 1 ∧ iter 109 83188385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9243154 ↔ P 83188385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 146, value 2. -/
theorem cell2_meet : iter 146 9243154 = iter 146 83188385 := by
  decide +kernel
/-- Cell 3 at j = 2005: u = 11 + 2005*16 = 32091, B = 18484498, arrivals 213/213. -/
theorem cell3_arrivals :
    iter 213 18484498 = 1 ∧ iter 213 166360481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18484498 ↔ P 166360481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 5928410. -/
theorem cell3_meet : iter 27 18484498 = iter 27 166360481 := by
  decide +kernel
/-- Cell 4 at j = 2005: u = 19 + 2005*32 = 64179, B = 36967186, arrivals 57/141. -/
theorem cell4_arrivals :
    iter 57 36967186 = 1 ∧ iter 141 332704673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36967186 ↔ P 332704673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 140, value 2. -/
theorem cell4_meet : iter 140 36967186 = iter 140 332704673 := by
  decide +kernel
/-- Cell 5 at j = 2005: u = 3 + 2005*64 = 128323, B = 73914130, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 73914130 = 1 ∧ iter 123 665227169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73914130 ↔ P 665227169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 5926493. -/
theorem cell5_meet : iter 29 73914130 = iter 29 665227169 := by
  decide +kernel
/-- Cell 6 at j = 2005: u = 99 + 2005*128 = 256739, B = 147881746, arrivals 151/113. -/
theorem cell6_arrivals :
    iter 151 147881746 = 1 ∧ iter 113 1330935713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147881746 ↔ P 1330935713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 147881746 = iter 150 1330935713 := by
  decide +kernel
/-- Cell 7 at j = 2005: u = 35 + 2005*256 = 513315, B = 295669522, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 295669522 = 1 ∧ iter 171 2661025697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295669522 ↔ P 2661025697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 61, value 712820. -/
theorem cell7_meet : iter 61 295669522 = iter 61 2661025697 := by
  decide +kernel
/-- Cell 8 at j = 2005: u = 419 + 2005*512 = 1026979, B = 591539986, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 591539986 = 1 ∧ iter 153 5323859873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 591539986 ↔ P 5323859873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 54, value 83468. -/
theorem cell8_meet : iter 54 591539986 = iter 54 5323859873 := by
  decide +kernel
/-- Cell 9 at j = 2005: u = 675 + 2005*1024 = 2053795, B = 1182986002, arrivals 154/154. -/
theorem cell9_arrivals :
    iter 154 1182986002 = 1 ∧ iter 154 10646874017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1182986002 ↔ P 10646874017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 24981788. -/
theorem cell9_meet : iter 23 1182986002 = iter 23 10646874017 := by
  decide +kernel
/-- Cell 10 at j = 2005: u = 163 + 2005*2048 = 4106403, B = 2365288210, arrivals 220/220. -/
theorem cell10_arrivals :
    iter 220 2365288210 = 1 ∧ iter 220 21287593889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2365288210 ↔ P 21287593889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 89, value 33869. -/
theorem cell10_meet : iter 89 2365288210 = iter 89 21287593889 := by
  decide +kernel
/-- Cell 11 at j = 2005: u = 1187 + 2005*4096 = 8213667, B = 4731072274, arrivals 202/156. -/
theorem cell11_arrivals :
    iter 202 4731072274 = 1 ∧ iter 156 42579650465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4731072274 ↔ P 42579650465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 201, value 2. -/
theorem cell11_meet : iter 201 4731072274 = iter 201 42579650465 := by
  decide +kernel
/-- Cell 12 at j = 2005: u = 7331 + 2005*8192 = 16432291, B = 9464999698, arrivals 222/260. -/
theorem cell12_arrivals :
    iter 222 9464999698 = 1 ∧ iter 260 85184997281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9464999698 ↔ P 85184997281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 259, value 2. -/
theorem cell12_meet : iter 259 9464999698 = iter 259 85184997281 := by
  decide +kernel
/-- Cell 13 at j = 2005: u = 3235 + 2005*16384 = 32853155, B = 18923417362, arrivals 177/134. -/
theorem cell13_arrivals :
    iter 177 18923417362 = 1 ∧ iter 134 170310756257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18923417362 ↔ P 170310756257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18923417362 ≠ iter k 170310756257 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2005: u = 11427 + 2005*32768 = 65711267, B = 37849689874, arrivals 102/224. -/
theorem cell14_arrivals :
    iter 102 37849689874 = 1 ∧ iter 224 340647208865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37849689874 ↔ P 340647208865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 37849689874 = iter 223 340647208865 := by
  decide +kernel
/-- Cell 16 at j = 2005: u = 27811 + 2005*131072 = 262827171, B = 151388450578, arrivals 104/126. -/
theorem cell16_arrivals :
    iter 104 151388450578 = 1 ∧ iter 126 1362496055201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151388450578 ↔ P 1362496055201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 125, value 2. -/
theorem cell16_meet : iter 125 151388450578 = iter 125 1362496055201 := by
  decide +kernel
/-- Cell 17 at j = 2005: u = 224419 + 2005*262144 = 525823139, B = 302874128146, arrivals 170/200. -/
theorem cell17_arrivals :
    iter 170 302874128146 = 1 ∧ iter 200 2725867153313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302874128146 ↔ P 2725867153313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 199, value 2. -/
theorem cell17_meet : iter 199 302874128146 = iter 199 2725867153313 := by
  decide +kernel
/-- Cell 18 at j = 2005: u = 93347 + 2005*524288 = 1051290787, B = 605543493394, arrivals 139/163. -/
theorem cell18_arrivals :
    iter 139 605543493394 = 1 ∧ iter 163 5449891440545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605543493394 ↔ P 5449891440545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 162, value 2. -/
theorem cell18_meet : iter 162 605543493394 = iter 162 5449891440545 := by
  decide +kernel
/-- Cell 28 at j = 2005: u = 409824419 + 2005*452984832 = 908644412579, B = 523379181645586, arrivals 144/144. -/
theorem cell28_arrivals :
    iter 144 523379181645586 = 1 ∧ iter 144 4710412634810273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523379181645586 ↔ P 4710412634810273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 170948603. -/
theorem cell28_meet : iter 58 523379181645586 = iter 58 4710412634810273 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2005: [1, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4620178 ≠ iter k 41581601 ∧
    iter k 18923417362 ≠ iter k 170310756257 :=
  ⟨cell1_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2005
