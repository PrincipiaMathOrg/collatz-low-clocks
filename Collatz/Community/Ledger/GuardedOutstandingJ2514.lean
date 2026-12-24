set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2514.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2514, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2514 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2514.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2514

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










/-- Cell 0 at j = 2514: u = 0 + 2514*2 = 5028, B = 2896210, arrivals 158/158. -/
theorem cell0_arrivals :
    iter 158 2896210 = 1 ∧ iter 158 26065889 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2896210 ↔ P 26065889 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 696662. -/
theorem cell0_meet : iter 29 2896210 = iter 29 26065889 := by
  decide +kernel
/-- Cell 1 at j = 2514: u = 1 + 2514*4 = 10057, B = 5792914, arrivals 159/75. -/
theorem cell1_arrivals :
    iter 159 5792914 = 1 ∧ iter 75 52136225 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5792914 ↔ P 52136225 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 5792914 = iter 158 52136225 := by
  decide +kernel
/-- Cell 2 at j = 2514: u = 7 + 2514*8 = 20119, B = 11588626, arrivals 68/206. -/
theorem cell2_arrivals :
    iter 68 11588626 = 1 ∧ iter 206 104297633 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11588626 ↔ P 104297633 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 205, value 2. -/
theorem cell2_meet : iter 205 11588626 = iter 205 104297633 := by
  decide +kernel
/-- Cell 3 at j = 2514: u = 11 + 2514*16 = 40235, B = 23175442, arrivals 161/115. -/
theorem cell3_arrivals :
    iter 161 23175442 = 1 ∧ iter 115 208578977 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23175442 ↔ P 208578977 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 160, value 2. -/
theorem cell3_meet : iter 160 23175442 = iter 160 208578977 := by
  decide +kernel
/-- Cell 4 at j = 2514: u = 19 + 2514*32 = 80467, B = 46349074, arrivals 116/151. -/
theorem cell4_arrivals :
    iter 116 46349074 = 1 ∧ iter 151 417141665 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46349074 ↔ P 417141665 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46349074 ≠ iter k 417141665 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2514: u = 3 + 2514*64 = 160899, B = 92677906, arrivals 125/209. -/
theorem cell5_arrivals :
    iter 125 92677906 = 1 ∧ iter 209 834101153 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92677906 ↔ P 834101153 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 208, value 2. -/
theorem cell5_meet : iter 208 92677906 = iter 208 834101153 := by
  decide +kernel
/-- Cell 6 at j = 2514: u = 99 + 2514*128 = 321891, B = 185409298, arrivals 126/164. -/
theorem cell6_arrivals :
    iter 126 185409298 = 1 ∧ iter 164 1668683681 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185409298 ↔ P 1668683681 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 163, value 2. -/
theorem cell6_meet : iter 163 185409298 = iter 163 1668683681 := by
  decide +kernel
/-- Cell 7 at j = 2514: u = 35 + 2514*256 = 643619, B = 370724626, arrivals 141/127. -/
theorem cell7_arrivals :
    iter 141 370724626 = 1 ∧ iter 127 3336521633 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370724626 ↔ P 3336521633 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 140, value 2. -/
theorem cell7_meet : iter 140 370724626 = iter 140 3336521633 := by
  decide +kernel
/-- Cell 8 at j = 2514: u = 419 + 2514*512 = 1287587, B = 741650194, arrivals 158/158. -/
theorem cell8_arrivals :
    iter 158 741650194 = 1 ∧ iter 158 6674851745 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741650194 ↔ P 6674851745 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 125294789. -/
theorem cell8_meet : iter 20 741650194 = iter 20 6674851745 := by
  decide +kernel
/-- Cell 9 at j = 2514: u = 675 + 2514*1024 = 2575011, B = 1483206418, arrivals 251/251. -/
theorem cell9_arrivals :
    iter 251 1483206418 = 1 ∧ iter 251 13348857761 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1483206418 ↔ P 13348857761 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 70473854. -/
theorem cell9_meet : iter 25 1483206418 = iter 25 13348857761 := by
  decide +kernel
/-- Cell 10 at j = 2514: u = 163 + 2514*2048 = 5148835, B = 2965729042, arrivals 252/92. -/
theorem cell10_arrivals :
    iter 252 2965729042 = 1 ∧ iter 92 26691561377 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2965729042 ↔ P 26691561377 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 251, value 2. -/
theorem cell10_meet : iter 251 2965729042 = iter 251 26691561377 := by
  decide +kernel
/-- Cell 11 at j = 2514: u = 1187 + 2514*4096 = 10298531, B = 5931953938, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 5931953938 = 1 ∧ iter 131 53387585441 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5931953938 ↔ P 53387585441 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 95, value 443. -/
theorem cell11_meet : iter 95 5931953938 = iter 95 53387585441 := by
  decide +kernel
/-- Cell 12 at j = 2514: u = 7331 + 2514*8192 = 20602019, B = 11866763026, arrivals 132/189. -/
theorem cell12_arrivals :
    iter 132 11866763026 = 1 ∧ iter 189 106800867233 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11866763026 ↔ P 106800867233 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11866763026 ≠ iter k 106800867233 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2514: u = 3235 + 2514*16384 = 41192611, B = 23726944018, arrivals 147/147. -/
theorem cell13_arrivals :
    iter 147 23726944018 = 1 ∧ iter 147 213542496161 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23726944018 ↔ P 213542496161 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 55, value 5021876. -/
theorem cell13_meet : iter 55 23726944018 = iter 55 213542496161 := by
  decide +kernel
/-- Cell 14 at j = 2514: u = 11427 + 2514*32768 = 82390179, B = 47456743186, arrivals 172/134. -/
theorem cell14_arrivals :
    iter 172 47456743186 = 1 ∧ iter 134 427110688673 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47456743186 ↔ P 427110688673 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 171, value 2. -/
theorem cell14_meet : iter 171 47456743186 = iter 171 427110688673 := by
  decide +kernel
/-- Cell 16 at j = 2514: u = 27811 + 2514*131072 = 329542819, B = 189816663826, arrivals 258/174. -/
theorem cell16_arrivals :
    iter 258 189816663826 = 1 ∧ iter 174 1708349974433 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189816663826 ↔ P 1708349974433 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 257, value 2. -/
theorem cell16_meet : iter 257 189816663826 = iter 257 1708349974433 := by
  decide +kernel
/-- Cell 17 at j = 2514: u = 224419 + 2514*262144 = 659254435, B = 379730554642, arrivals 137/164. -/
theorem cell17_arrivals :
    iter 137 379730554642 = 1 ∧ iter 164 3417574991777 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379730554642 ↔ P 3417574991777 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 379730554642 ≠ iter k 3417574991777 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2514: u = 93347 + 2514*524288 = 1318153379, B = 759256346386, arrivals 222/222. -/
theorem cell18_arrivals :
    iter 222 759256346386 = 1 ∧ iter 222 6833307117473 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759256346386 ↔ P 6833307117473 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 85, value 19327430. -/
theorem cell18_meet : iter 85 759256346386 = iter 85 6833307117473 := by
  decide +kernel
/-- Cell 28 at j = 2514: u = 409824419 + 2514*452984832 = 1139213692067, B = 656187086630674, arrivals 227/170. -/
theorem cell28_arrivals :
    iter 227 656187086630674 = 1 ∧ iter 170 5905683779676065 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 656187086630674 ↔ P 5905683779676065 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 656187086630674 ≠ iter k 5905683779676065 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 2514: [4, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 46349074 ≠ iter k 417141665 ∧
    iter k 11866763026 ≠ iter k 106800867233 ∧
    iter k 379730554642 ≠ iter k 3417574991777 ∧
    iter k 656187086630674 ≠ iter k 5905683779676065 :=
  ⟨cell4_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2514
