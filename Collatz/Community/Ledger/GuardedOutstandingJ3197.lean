set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3197.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3197, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3197 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3197.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3197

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










/-- Cell 0 at j = 3197: u = 0 + 3197*2 = 6394, B = 3683026, arrivals 133/171. -/
theorem cell0_arrivals :
    iter 133 3683026 = 1 ∧ iter 171 33147233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3683026 ↔ P 33147233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3683026 = iter 170 33147233 := by
  decide +kernel
/-- Cell 1 at j = 3197: u = 1 + 3197*4 = 12789, B = 7366546, arrivals 134/96. -/
theorem cell1_arrivals :
    iter 134 7366546 = 1 ∧ iter 96 66298913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7366546 ↔ P 66298913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 133, value 2. -/
theorem cell1_meet : iter 133 7366546 = iter 133 66298913 := by
  decide +kernel
/-- Cell 2 at j = 3197: u = 7 + 3197*8 = 25583, B = 14735890, arrivals 181/181. -/
theorem cell2_arrivals :
    iter 181 14735890 = 1 ∧ iter 181 132623009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14735890 ↔ P 132623009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 787691. -/
theorem cell2_meet : iter 28 14735890 = iter 28 132623009 := by
  decide +kernel
/-- Cell 3 at j = 3197: u = 11 + 3197*16 = 51163, B = 29469970, arrivals 136/174. -/
theorem cell3_arrivals :
    iter 136 29469970 = 1 ∧ iter 174 265229729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29469970 ↔ P 265229729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 173, value 2. -/
theorem cell3_meet : iter 173 29469970 = iter 173 265229729 := by
  decide +kernel
/-- Cell 4 at j = 3197: u = 19 + 3197*32 = 102323, B = 58938130, arrivals 99/197. -/
theorem cell4_arrivals :
    iter 99 58938130 = 1 ∧ iter 197 530443169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58938130 ↔ P 530443169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 58938130 = iter 196 530443169 := by
  decide +kernel
/-- Cell 5 at j = 3197: u = 3 + 3197*64 = 204611, B = 117856018, arrivals 203/92. -/
theorem cell5_arrivals :
    iter 203 117856018 = 1 ∧ iter 92 1060704161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117856018 ↔ P 1060704161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117856018 ≠ iter k 1060704161 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3197: u = 99 + 3197*128 = 409315, B = 235765522, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 235765522 = 1 ∧ iter 185 2121889697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235765522 ↔ P 2121889697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 14936384. -/
theorem cell6_meet : iter 23 235765522 = iter 23 2121889697 := by
  decide +kernel
/-- Cell 7 at j = 3197: u = 35 + 3197*256 = 818467, B = 471437074, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 471437074 = 1 ∧ iter 178 4242933665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471437074 ↔ P 4242933665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 118, value 182. -/
theorem cell7_meet : iter 118 471437074 = iter 118 4242933665 := by
  decide +kernel
/-- Cell 8 at j = 3197: u = 419 + 3197*512 = 1637283, B = 943075090, arrivals 187/179. -/
theorem cell8_arrivals :
    iter 187 943075090 = 1 ∧ iter 179 8487675809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943075090 ↔ P 8487675809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 186, value 2. -/
theorem cell8_meet : iter 186 943075090 = iter 186 8487675809 := by
  decide +kernel
/-- Cell 9 at j = 3197: u = 675 + 3197*1024 = 3274403, B = 1886056210, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1886056210 = 1 ∧ iter 188 16974505889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1886056210 ↔ P 16974505889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 4200707. -/
theorem cell9_meet : iter 31 1886056210 = iter 31 16974505889 := by
  decide +kernel
/-- Cell 10 at j = 3197: u = 163 + 3197*2048 = 6547619, B = 3771428626, arrivals 105/151. -/
theorem cell10_arrivals :
    iter 105 3771428626 = 1 ∧ iter 151 33942857633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3771428626 ↔ P 33942857633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 3771428626 = iter 150 33942857633 := by
  decide +kernel
/-- Cell 11 at j = 3197: u = 1187 + 3197*4096 = 13096099, B = 7543353106, arrivals 201/201. -/
theorem cell11_arrivals :
    iter 201 7543353106 = 1 ∧ iter 201 67890177953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7543353106 ↔ P 67890177953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 35, value 255163430. -/
theorem cell11_meet : iter 35 7543353106 = iter 35 67890177953 := by
  decide +kernel
/-- Cell 12 at j = 3197: u = 7331 + 3197*8192 = 26197155, B = 15089561362, arrivals 191/205. -/
theorem cell12_arrivals :
    iter 191 15089561362 = 1 ∧ iter 205 135806052257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15089561362 ↔ P 135806052257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 15089561362 = iter 204 135806052257 := by
  decide +kernel
/-- Cell 13 at j = 3197: u = 3235 + 3197*16384 = 52382883, B = 30172540690, arrivals 184/276. -/
theorem cell13_arrivals :
    iter 184 30172540690 = 1 ∧ iter 276 271552866209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30172540690 ↔ P 271552866209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 275, value 2. -/
theorem cell13_meet : iter 275 30172540690 = iter 275 271552866209 := by
  decide +kernel
/-- Cell 14 at j = 3197: u = 11427 + 3197*32768 = 104770723, B = 60347936530, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 60347936530 = 1 ∧ iter 128 543131428769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60347936530 ↔ P 543131428769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 121105187. -/
theorem cell14_meet : iter 47 60347936530 = iter 47 543131428769 := by
  decide +kernel
/-- Cell 16 at j = 3197: u = 27811 + 3197*131072 = 419064995, B = 241381437202, arrivals 125/233. -/
theorem cell16_arrivals :
    iter 125 241381437202 = 1 ∧ iter 233 2172432934817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241381437202 ↔ P 2172432934817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 241381437202 = iter 232 2172432934817 := by
  decide +kernel
/-- Cell 17 at j = 3197: u = 224419 + 3197*262144 = 838298787, B = 482860101394, arrivals 253/226. -/
theorem cell17_arrivals :
    iter 253 482860101394 = 1 ∧ iter 226 4345740912545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 482860101394 ↔ P 4345740912545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 482860101394 ≠ iter k 4345740912545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3197: u = 93347 + 3197*524288 = 1676242083, B = 965515439890, arrivals 235/235. -/
theorem cell18_arrivals :
    iter 235 965515439890 = 1 ∧ iter 235 8689638959009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 965515439890 ↔ P 8689638959009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 154, value 695. -/
theorem cell18_meet : iter 154 965515439890 = iter 154 8689638959009 := by
  decide +kernel
/-- Cell 28 at j = 3197: u = 409824419 + 3197*452984832 = 1448602332323, B = 834394943418130, arrivals 216/316. -/
theorem cell28_arrivals :
    iter 216 834394943418130 = 1 ∧ iter 316 7509554490763169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 834394943418130 ↔ P 7509554490763169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 315, value 2. -/
theorem cell28_meet : iter 315 834394943418130 = iter 315 7509554490763169 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3197: [5, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 117856018 ≠ iter k 1060704161 ∧
    iter k 482860101394 ≠ iter k 4345740912545 :=
  ⟨cell5_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3197
