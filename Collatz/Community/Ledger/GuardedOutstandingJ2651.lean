set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2651.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2651, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2651 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2651.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2651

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










/-- Cell 0 at j = 2651: u = 0 + 2651*2 = 5302, B = 3054034, arrivals 90/147. -/
theorem cell0_arrivals :
    iter 90 3054034 = 1 ∧ iter 147 27486305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3054034 ↔ P 27486305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3054034 ≠ iter k 27486305 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2651: u = 1 + 2651*4 = 10605, B = 6108562, arrivals 148/148. -/
theorem cell1_arrivals :
    iter 148 6108562 = 1 ∧ iter 148 54977057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6108562 ↔ P 54977057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 128999. -/
theorem cell1_meet : iter 23 6108562 = iter 23 54977057 := by
  decide +kernel
/-- Cell 2 at j = 2651: u = 7 + 2651*8 = 21215, B = 12219922, arrivals 122/111. -/
theorem cell2_arrivals :
    iter 122 12219922 = 1 ∧ iter 111 109979297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12219922 ↔ P 109979297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12219922 ≠ iter k 109979297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2651: u = 11 + 2651*16 = 42427, B = 24438034, arrivals 150/188. -/
theorem cell3_arrivals :
    iter 150 24438034 = 1 ∧ iter 188 219942305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24438034 ↔ P 219942305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 187, value 2. -/
theorem cell3_meet : iter 187 24438034 = iter 187 219942305 := by
  decide +kernel
/-- Cell 4 at j = 2651: u = 19 + 2651*32 = 84851, B = 48874258, arrivals 94/151. -/
theorem cell4_arrivals :
    iter 94 48874258 = 1 ∧ iter 151 439868321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48874258 ↔ P 439868321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 48874258 ≠ iter k 439868321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2651: u = 3 + 2651*64 = 169667, B = 97728274, arrivals 152/133. -/
theorem cell5_arrivals :
    iter 152 97728274 = 1 ∧ iter 133 879554465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97728274 ↔ P 879554465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97728274 ≠ iter k 879554465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2651: u = 99 + 2651*128 = 339427, B = 195510034, arrivals 191/153. -/
theorem cell6_arrivals :
    iter 191 195510034 = 1 ∧ iter 153 1759590305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195510034 ↔ P 1759590305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 195510034 = iter 190 1759590305 := by
  decide +kernel
/-- Cell 7 at j = 2651: u = 35 + 2651*256 = 678691, B = 390926098, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 390926098 = 1 ∧ iter 97 3518334881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 390926098 ↔ P 3518334881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 46, value 1569008. -/
theorem cell7_meet : iter 46 390926098 = iter 46 3518334881 := by
  decide +kernel
/-- Cell 8 at j = 2651: u = 419 + 2651*512 = 1357731, B = 782053138, arrivals 155/212. -/
theorem cell8_arrivals :
    iter 155 782053138 = 1 ∧ iter 212 7038478241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782053138 ↔ P 7038478241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 782053138 ≠ iter k 7038478241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2651: u = 675 + 2651*1024 = 2715299, B = 1564012306, arrivals 156/156. -/
theorem cell9_arrivals :
    iter 156 1564012306 = 1 ∧ iter 156 14076110753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1564012306 ↔ P 14076110753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 389. -/
theorem cell9_meet : iter 79 1564012306 = iter 79 14076110753 := by
  decide +kernel
/-- Cell 10 at j = 2651: u = 163 + 2651*2048 = 5429411, B = 3127340818, arrivals 100/100. -/
theorem cell10_arrivals :
    iter 100 3127340818 = 1 ∧ iter 100 28146067361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3127340818 ↔ P 28146067361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 38, value 4407761. -/
theorem cell10_meet : iter 38 3127340818 = iter 38 28146067361 := by
  decide +kernel
/-- Cell 11 at j = 2651: u = 1187 + 2651*4096 = 10859683, B = 6255177490, arrivals 139/215. -/
theorem cell11_arrivals :
    iter 139 6255177490 = 1 ∧ iter 215 56296597409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6255177490 ↔ P 56296597409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 214, value 2. -/
theorem cell11_meet : iter 214 6255177490 = iter 214 56296597409 := by
  decide +kernel
/-- Cell 12 at j = 2651: u = 7331 + 2651*8192 = 21724323, B = 12513210130, arrivals 143/143. -/
theorem cell12_arrivals :
    iter 143 12513210130 = 1 ∧ iter 143 112618891169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12513210130 ↔ P 112618891169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 66, value 229085030. -/
theorem cell12_meet : iter 66 12513210130 = iter 66 112618891169 := by
  decide +kernel
/-- Cell 13 at j = 2651: u = 3235 + 2651*16384 = 43437219, B = 25019838226, arrivals 179/282. -/
theorem cell13_arrivals :
    iter 179 25019838226 = 1 ∧ iter 282 225178544033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25019838226 ↔ P 225178544033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25019838226 ≠ iter k 225178544033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2651: u = 11427 + 2651*32768 = 86879395, B = 50042531602, arrivals 161/199. -/
theorem cell14_arrivals :
    iter 161 50042531602 = 1 ∧ iter 199 450382784417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50042531602 ↔ P 450382784417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 50042531602 = iter 198 450382784417 := by
  decide +kernel
/-- Cell 16 at j = 2651: u = 27811 + 2651*131072 = 347499683, B = 200159817490, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 200159817490 = 1 ∧ iter 193 1801438357409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200159817490 ↔ P 1801438357409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 396270803. -/
theorem cell16_meet : iter 28 200159817490 = iter 28 1801438357409 := by
  decide +kernel
/-- Cell 17 at j = 2651: u = 224419 + 2651*262144 = 695168163, B = 400416861970, arrivals 126/248. -/
theorem cell17_arrivals :
    iter 126 400416861970 = 1 ∧ iter 248 3603751757729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400416861970 ↔ P 3603751757729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 247, value 2. -/
theorem cell17_meet : iter 247 400416861970 = iter 247 3603751757729 := by
  decide +kernel
/-- Cell 18 at j = 2651: u = 93347 + 2651*524288 = 1389980835, B = 800628961042, arrivals 146/192. -/
theorem cell18_arrivals :
    iter 146 800628961042 = 1 ∧ iter 192 7205660649377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800628961042 ↔ P 7205660649377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 191, value 2. -/
theorem cell18_meet : iter 191 800628961042 = iter 191 7205660649377 := by
  decide +kernel
/-- Cell 28 at j = 2651: u = 409824419 + 2651*452984832 = 1201272614051, B = 691933025693458, arrivals 235/151. -/
theorem cell28_arrivals :
    iter 235 691933025693458 = 1 ∧ iter 151 6227397231241121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691933025693458 ↔ P 6227397231241121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 691933025693458 = iter 234 6227397231241121 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2651: [0, 2, 4, 5, 8, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3054034 ≠ iter k 27486305 ∧
    iter k 12219922 ≠ iter k 109979297 ∧
    iter k 48874258 ≠ iter k 439868321 ∧
    iter k 97728274 ≠ iter k 879554465 ∧
    iter k 782053138 ≠ iter k 7038478241 ∧
    iter k 25019838226 ≠ iter k 225178544033 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2651
