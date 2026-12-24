set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2476.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2476, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2476 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2476.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2476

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










/-- Cell 0 at j = 2476: u = 0 + 2476*2 = 4952, B = 2852434, arrivals 131/123. -/
theorem cell0_arrivals :
    iter 131 2852434 = 1 ∧ iter 123 25671905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2852434 ↔ P 25671905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 2852434 = iter 130 25671905 := by
  decide +kernel
/-- Cell 1 at j = 2476: u = 1 + 2476*4 = 9905, B = 5705362, arrivals 132/178. -/
theorem cell1_arrivals :
    iter 132 5705362 = 1 ∧ iter 178 51348257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5705362 ↔ P 51348257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 177, value 2. -/
theorem cell1_meet : iter 177 5705362 = iter 177 51348257 := by
  decide +kernel
/-- Cell 2 at j = 2476: u = 7 + 2476*8 = 19815, B = 11413522, arrivals 71/179. -/
theorem cell2_arrivals :
    iter 71 11413522 = 1 ∧ iter 179 102721697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11413522 ↔ P 102721697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 178, value 2. -/
theorem cell2_meet : iter 178 11413522 = iter 178 102721697 := by
  decide +kernel
/-- Cell 3 at j = 2476: u = 11 + 2476*16 = 39627, B = 22825234, arrivals 88/199. -/
theorem cell3_arrivals :
    iter 88 22825234 = 1 ∧ iter 199 205427105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22825234 ↔ P 205427105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22825234 ≠ iter k 205427105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2476: u = 19 + 2476*32 = 79251, B = 45648658, arrivals 170/181. -/
theorem cell4_arrivals :
    iter 170 45648658 = 1 ∧ iter 181 410837921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45648658 ↔ P 410837921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 45648658 ≠ iter k 410837921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2476: u = 3 + 2476*64 = 158467, B = 91277074, arrivals 144/136. -/
theorem cell5_arrivals :
    iter 144 91277074 = 1 ∧ iter 136 821493665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91277074 ↔ P 821493665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 91277074 = iter 143 821493665 := by
  decide +kernel
/-- Cell 6 at j = 2476: u = 99 + 2476*128 = 317027, B = 182607634, arrivals 191/75. -/
theorem cell6_arrivals :
    iter 191 182607634 = 1 ∧ iter 75 1643468705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182607634 ↔ P 1643468705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 182607634 = iter 190 1643468705 := by
  decide +kernel
/-- Cell 7 at j = 2476: u = 35 + 2476*256 = 633891, B = 365121298, arrivals 76/76. -/
theorem cell7_arrivals :
    iter 76 365121298 = 1 ∧ iter 76 3286091681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365121298 ↔ P 3286091681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 36553358. -/
theorem cell7_meet : iter 16 365121298 = iter 16 3286091681 := by
  decide +kernel
/-- Cell 8 at j = 2476: u = 419 + 2476*512 = 1268131, B = 730443538, arrivals 139/82. -/
theorem cell8_arrivals :
    iter 139 730443538 = 1 ∧ iter 82 6573991841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 730443538 ↔ P 6573991841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 730443538 ≠ iter k 6573991841 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2476: u = 675 + 2476*1024 = 2536099, B = 1460793106, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1460793106 = 1 ∧ iter 186 13147137953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1460793106 ↔ P 13147137953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 884. -/
theorem cell9_meet : iter 111 1460793106 = iter 111 13147137953 := by
  decide +kernel
/-- Cell 10 at j = 2476: u = 163 + 2476*2048 = 5071011, B = 2920902418, arrivals 168/149. -/
theorem cell10_arrivals :
    iter 168 2920902418 = 1 ∧ iter 149 26288121761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2920902418 ↔ P 26288121761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2920902418 ≠ iter k 26288121761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2476: u = 1187 + 2476*4096 = 10142883, B = 5842300690, arrivals 196/169. -/
theorem cell11_arrivals :
    iter 196 5842300690 = 1 ∧ iter 169 52580706209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5842300690 ↔ P 52580706209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5842300690 ≠ iter k 52580706209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2476: u = 7331 + 2476*8192 = 20290723, B = 11687456530, arrivals 170/197. -/
theorem cell12_arrivals :
    iter 170 11687456530 = 1 ∧ iter 197 105187108769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11687456530 ↔ P 105187108769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11687456530 ≠ iter k 105187108769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2476: u = 3235 + 2476*16384 = 40570019, B = 23368331026, arrivals 263/152. -/
theorem cell13_arrivals :
    iter 263 23368331026 = 1 ∧ iter 152 210314979233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23368331026 ↔ P 210314979233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23368331026 ≠ iter k 210314979233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2476: u = 11427 + 2476*32768 = 81144995, B = 46739517202, arrivals 172/172. -/
theorem cell14_arrivals :
    iter 172 46739517202 = 1 ∧ iter 172 420655654817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46739517202 ↔ P 420655654817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 39, value 98813945. -/
theorem cell14_meet : iter 39 46739517202 = iter 39 420655654817 := by
  decide +kernel
/-- Cell 16 at j = 2476: u = 27811 + 2476*131072 = 324562083, B = 186947759890, arrivals 220/220. -/
theorem cell16_arrivals :
    iter 220 186947759890 = 1 ∧ iter 220 1682529839009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186947759890 ↔ P 1682529839009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 666957341. -/
theorem cell16_meet : iter 43 186947759890 = iter 43 1682529839009 := by
  decide +kernel
/-- Cell 17 at j = 2476: u = 224419 + 2476*262144 = 649292963, B = 373992746770, arrivals 86/202. -/
theorem cell17_arrivals :
    iter 86 373992746770 = 1 ∧ iter 202 3365934720929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373992746770 ↔ P 3365934720929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 373992746770 = iter 201 3365934720929 := by
  decide +kernel
/-- Cell 18 at j = 2476: u = 93347 + 2476*524288 = 1298230435, B = 747780730642, arrivals 157/157. -/
theorem cell18_arrivals :
    iter 157 747780730642 = 1 ∧ iter 157 6730026575777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747780730642 ↔ P 6730026575777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 52, value 140684375. -/
theorem cell18_meet : iter 52 747780730642 = iter 52 6730026575777 := by
  decide +kernel
/-- Cell 28 at j = 2476: u = 409824419 + 2476*452984832 = 1122000268451, B = 646272154627858, arrivals 246/265. -/
theorem cell28_arrivals :
    iter 246 646272154627858 = 1 ∧ iter 265 5816449391650721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 646272154627858 ↔ P 5816449391650721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 646272154627858 ≠ iter k 5816449391650721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2476: [3, 4, 8, 10, 11, 12, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22825234 ≠ iter k 205427105 ∧
    iter k 45648658 ≠ iter k 410837921 ∧
    iter k 730443538 ≠ iter k 6573991841 ∧
    iter k 2920902418 ≠ iter k 26288121761 ∧
    iter k 5842300690 ≠ iter k 52580706209 ∧
    iter k 11687456530 ≠ iter k 105187108769 ∧
    iter k 23368331026 ≠ iter k 210314979233 ∧
    iter k 646272154627858 ≠ iter k 5816449391650721 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2476
