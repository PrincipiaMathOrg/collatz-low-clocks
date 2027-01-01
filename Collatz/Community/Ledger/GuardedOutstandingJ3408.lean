set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3408.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3408, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3408 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3408.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3408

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










/-- Cell 0 at j = 3408: u = 0 + 3408*2 = 6816, B = 3926098, arrivals 68/103. -/
theorem cell0_arrivals :
    iter 68 3926098 = 1 ∧ iter 103 35334881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3926098 ↔ P 35334881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3926098 ≠ iter k 35334881 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3408: u = 1 + 3408*4 = 13633, B = 7852690, arrivals 58/188. -/
theorem cell1_arrivals :
    iter 58 7852690 = 1 ∧ iter 188 70674209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7852690 ↔ P 70674209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 7852690 = iter 187 70674209 := by
  decide +kernel
/-- Cell 2 at j = 3408: u = 7 + 3408*8 = 27271, B = 15708178, arrivals 162/116. -/
theorem cell2_arrivals :
    iter 162 15708178 = 1 ∧ iter 116 141373601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15708178 ↔ P 141373601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15708178 = iter 161 141373601 := by
  decide +kernel
/-- Cell 3 at j = 3408: u = 11 + 3408*16 = 54539, B = 31414546, arrivals 163/133. -/
theorem cell3_arrivals :
    iter 163 31414546 = 1 ∧ iter 133 282730913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31414546 ↔ P 282730913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 31414546 = iter 162 282730913 := by
  decide +kernel
/-- Cell 4 at j = 3408: u = 19 + 3408*32 = 109075, B = 62827282, arrivals 164/107. -/
theorem cell4_arrivals :
    iter 164 62827282 = 1 ∧ iter 107 565445537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62827282 ↔ P 565445537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62827282 ≠ iter k 565445537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3408: u = 3 + 3408*64 = 218115, B = 125634322, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 125634322 = 1 ∧ iter 108 1130708897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125634322 ↔ P 1130708897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 75, value 4493. -/
theorem cell5_meet : iter 75 125634322 = iter 75 1130708897 := by
  decide +kernel
/-- Cell 6 at j = 3408: u = 99 + 3408*128 = 436323, B = 251322130, arrivals 136/136. -/
theorem cell6_arrivals :
    iter 136 251322130 = 1 ∧ iter 136 2261899169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251322130 ↔ P 2261899169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 87, value 43193. -/
theorem cell6_meet : iter 87 251322130 = iter 87 2261899169 := by
  decide +kernel
/-- Cell 7 at j = 3408: u = 35 + 3408*256 = 872483, B = 502550290, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 502550290 = 1 ∧ iter 110 4522952609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502550290 ↔ P 4522952609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 50311775. -/
theorem cell7_meet : iter 16 502550290 = iter 16 4522952609 := by
  decide +kernel
/-- Cell 8 at j = 3408: u = 419 + 3408*512 = 1745315, B = 1005301522, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 1005301522 = 1 ∧ iter 138 9047713697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005301522 ↔ P 9047713697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 75482750. -/
theorem cell8_meet : iter 18 1005301522 = iter 18 9047713697 := by
  decide +kernel
/-- Cell 9 at j = 3408: u = 675 + 3408*1024 = 3490467, B = 2010509074, arrivals 139/169. -/
theorem cell9_arrivals :
    iter 139 2010509074 = 1 ∧ iter 169 18094581665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2010509074 ↔ P 18094581665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 2010509074 = iter 168 18094581665 := by
  decide +kernel
/-- Cell 10 at j = 3408: u = 163 + 3408*2048 = 6979747, B = 4020334354, arrivals 151/178. -/
theorem cell10_arrivals :
    iter 151 4020334354 = 1 ∧ iter 178 36183009185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4020334354 ↔ P 36183009185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4020334354 ≠ iter k 36183009185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3408: u = 1187 + 3408*4096 = 13960355, B = 8041164562, arrivals 68/133. -/
theorem cell11_arrivals :
    iter 68 8041164562 = 1 ∧ iter 133 72370481057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8041164562 ↔ P 72370481057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8041164562 ≠ iter k 72370481057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3408: u = 7331 + 3408*8192 = 27925667, B = 16085184274, arrivals 145/210. -/
theorem cell12_arrivals :
    iter 145 16085184274 = 1 ∧ iter 210 144766658465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16085184274 ↔ P 144766658465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16085184274 ≠ iter k 144766658465 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3408: u = 3235 + 3408*16384 = 55839907, B = 32163786514, arrivals 173/162. -/
theorem cell13_arrivals :
    iter 173 32163786514 = 1 ∧ iter 162 289474078625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32163786514 ↔ P 289474078625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32163786514 ≠ iter k 289474078625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3408: u = 11427 + 3408*32768 = 111684771, B = 64330428178, arrivals 201/201. -/
theorem cell14_arrivals :
    iter 201 64330428178 = 1 ∧ iter 201 578973853601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64330428178 ↔ P 578973853601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 74, value 170390. -/
theorem cell14_meet : iter 74 64330428178 = iter 74 578973853601 := by
  decide +kernel
/-- Cell 16 at j = 3408: u = 27811 + 3408*131072 = 446721187, B = 257311403794, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 257311403794 = 1 ∧ iter 184 2315802634145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257311403794 ↔ P 2315802634145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 45, value 25499657. -/
theorem cell16_meet : iter 45 257311403794 = iter 45 2315802634145 := by
  decide +kernel
/-- Cell 17 at j = 3408: u = 224419 + 3408*262144 = 893611171, B = 514720034578, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 514720034578 = 1 ∧ iter 177 4632480311201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514720034578 ↔ P 4632480311201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 96, value 1554653. -/
theorem cell17_meet : iter 96 514720034578 = iter 96 4632480311201 := by
  decide +kernel
/-- Cell 18 at j = 3408: u = 93347 + 3408*524288 = 1786866851, B = 1029235306258, arrivals 148/270. -/
theorem cell18_arrivals :
    iter 148 1029235306258 = 1 ∧ iter 270 9263117756321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029235306258 ↔ P 9263117756321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1029235306258 = iter 269 9263117756321 := by
  decide +kernel
/-- Cell 28 at j = 3408: u = 409824419 + 3408*452984832 = 1544182131875, B = 889448907960082, arrivals 221/294. -/
theorem cell28_arrivals :
    iter 221 889448907960082 = 1 ∧ iter 294 8005040171640737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889448907960082 ↔ P 8005040171640737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 889448907960082 ≠ iter k 8005040171640737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3408: [0, 4, 10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3926098 ≠ iter k 35334881 ∧
    iter k 62827282 ≠ iter k 565445537 ∧
    iter k 4020334354 ≠ iter k 36183009185 ∧
    iter k 8041164562 ≠ iter k 72370481057 ∧
    iter k 16085184274 ≠ iter k 144766658465 ∧
    iter k 32163786514 ≠ iter k 289474078625 ∧
    iter k 889448907960082 ≠ iter k 8005040171640737 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3408
