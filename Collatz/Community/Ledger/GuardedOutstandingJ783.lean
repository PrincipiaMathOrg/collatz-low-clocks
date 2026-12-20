set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 783.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 783, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 783 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 783.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ783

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










/-- Cell 0 at j = 783: u = 0 + 783*2 = 1566, B = 902098, arrivals 47/93. -/
theorem cell0_arrivals :
    iter 47 902098 = 1 ∧ iter 93 8118881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 902098 ↔ P 8118881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 92, value 2. -/
theorem cell0_meet : iter 92 902098 = iter 92 8118881 := by
  decide +kernel
/-- Cell 1 at j = 783: u = 1 + 783*4 = 3133, B = 1804690, arrivals 78/113. -/
theorem cell1_arrivals :
    iter 78 1804690 = 1 ∧ iter 113 16242209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1804690 ↔ P 16242209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1804690 ≠ iter k 16242209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 783: u = 7 + 783*8 = 6271, B = 3612178, arrivals 133/190. -/
theorem cell2_arrivals :
    iter 133 3612178 = 1 ∧ iter 190 32509601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3612178 ↔ P 32509601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3612178 ≠ iter k 32509601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 783: u = 11 + 783*16 = 12539, B = 7222546, arrivals 153/69. -/
theorem cell3_arrivals :
    iter 153 7222546 = 1 ∧ iter 69 65002913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7222546 ↔ P 65002913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 152, value 2. -/
theorem cell3_meet : iter 152 7222546 = iter 152 65002913 := by
  decide +kernel
/-- Cell 4 at j = 783: u = 19 + 783*32 = 25075, B = 14443282, arrivals 81/81. -/
theorem cell4_arrivals :
    iter 81 14443282 = 1 ∧ iter 81 129989537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14443282 ↔ P 129989537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 16085. -/
theorem cell4_meet : iter 32 14443282 = iter 32 129989537 := by
  decide +kernel
/-- Cell 5 at j = 783: u = 3 + 783*64 = 50115, B = 28866322, arrivals 117/98. -/
theorem cell5_arrivals :
    iter 117 28866322 = 1 ∧ iter 98 259796897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28866322 ↔ P 259796897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 28866322 ≠ iter k 259796897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 783: u = 99 + 783*128 = 100323, B = 57786130, arrivals 167/167. -/
theorem cell6_arrivals :
    iter 167 57786130 = 1 ∧ iter 167 520075169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57786130 ↔ P 520075169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 1544447. -/
theorem cell6_meet : iter 29 57786130 = iter 29 520075169 := by
  decide +kernel
/-- Cell 7 at j = 783: u = 35 + 783*256 = 200483, B = 115478290, arrivals 68/68. -/
theorem cell7_arrivals :
    iter 68 115478290 = 1 ∧ iter 68 1039304609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115478290 ↔ P 1039304609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 26011955. -/
theorem cell7_meet : iter 18 115478290 = iter 18 1039304609 := by
  decide +kernel
/-- Cell 8 at j = 783: u = 419 + 783*512 = 401315, B = 231157522, arrivals 166/177. -/
theorem cell8_arrivals :
    iter 166 231157522 = 1 ∧ iter 177 2080417697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231157522 ↔ P 2080417697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 231157522 ≠ iter k 2080417697 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 783: u = 675 + 783*1024 = 802467, B = 462221074, arrivals 186/159. -/
theorem cell9_arrivals :
    iter 186 462221074 = 1 ∧ iter 159 4159989665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462221074 ↔ P 4159989665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 462221074 ≠ iter k 4159989665 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 783: u = 163 + 783*2048 = 1603747, B = 923758354, arrivals 122/125. -/
theorem cell10_arrivals :
    iter 122 923758354 = 1 ∧ iter 125 8313825185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923758354 ↔ P 8313825185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 923758354 ≠ iter k 8313825185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 783: u = 1187 + 783*4096 = 3208355, B = 1848012562, arrivals 161/104. -/
theorem cell11_arrivals :
    iter 161 1848012562 = 1 ∧ iter 104 16632113057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1848012562 ↔ P 16632113057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1848012562 ≠ iter k 16632113057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 783: u = 7331 + 783*8192 = 6421667, B = 3698880274, arrivals 170/143. -/
theorem cell12_arrivals :
    iter 170 3698880274 = 1 ∧ iter 143 33289922465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3698880274 ↔ P 33289922465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3698880274 ≠ iter k 33289922465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 783: u = 3235 + 783*16384 = 12831907, B = 7391178514, arrivals 106/171. -/
theorem cell13_arrivals :
    iter 106 7391178514 = 1 ∧ iter 171 66520606625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7391178514 ↔ P 66520606625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7391178514 ≠ iter k 66520606625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 783: u = 11427 + 783*32768 = 25668771, B = 14785212178, arrivals 202/229. -/
theorem cell14_arrivals :
    iter 202 14785212178 = 1 ∧ iter 229 133066909601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14785212178 ↔ P 133066909601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14785212178 ≠ iter k 133066909601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 783: u = 27811 + 783*131072 = 102657187, B = 59130539794, arrivals 109/193. -/
theorem cell16_arrivals :
    iter 109 59130539794 = 1 ∧ iter 193 532174858145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59130539794 ↔ P 532174858145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 59130539794 = iter 192 532174858145 := by
  decide +kernel
/-- Cell 17 at j = 783: u = 224419 + 783*262144 = 205483171, B = 118358306578, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 118358306578 = 1 ∧ iter 175 1065224759201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118358306578 ↔ P 1065224759201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 90, value 31385. -/
theorem cell17_meet : iter 90 118358306578 = iter 90 1065224759201 := by
  decide +kernel
/-- Cell 18 at j = 783: u = 93347 + 783*524288 = 410610851, B = 236511850258, arrivals 233/114. -/
theorem cell18_arrivals :
    iter 233 236511850258 = 1 ∧ iter 114 2128606652321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236511850258 ↔ P 2128606652321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 236511850258 ≠ iter k 2128606652321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 783: u = 409824419 + 783*452984832 = 355096947875, B = 204535841976082, arrivals 192/341. -/
theorem cell28_arrivals :
    iter 192 204535841976082 = 1 ∧ iter 341 1840822577784737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204535841976082 ↔ P 1840822577784737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 204535841976082 ≠ iter k 1840822577784737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 783: [1, 2, 5, 8, 9, 10, 11, 12, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1804690 ≠ iter k 16242209 ∧
    iter k 3612178 ≠ iter k 32509601 ∧
    iter k 28866322 ≠ iter k 259796897 ∧
    iter k 231157522 ≠ iter k 2080417697 ∧
    iter k 462221074 ≠ iter k 4159989665 ∧
    iter k 923758354 ≠ iter k 8313825185 ∧
    iter k 1848012562 ≠ iter k 16632113057 ∧
    iter k 3698880274 ≠ iter k 33289922465 ∧
    iter k 7391178514 ≠ iter k 66520606625 ∧
    iter k 14785212178 ≠ iter k 133066909601 ∧
    iter k 236511850258 ≠ iter k 2128606652321 ∧
    iter k 204535841976082 ≠ iter k 1840822577784737 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ783
