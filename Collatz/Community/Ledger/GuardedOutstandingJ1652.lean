set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1652.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1652, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1652 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1652.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1652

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










/-- Cell 0 at j = 1652: u = 0 + 1652*2 = 3304, B = 1903186, arrivals 102/178. -/
theorem cell0_arrivals :
    iter 102 1903186 = 1 ∧ iter 178 17128673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1903186 ↔ P 17128673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 1903186 = iter 177 17128673 := by
  decide +kernel
/-- Cell 1 at j = 1652: u = 1 + 1652*4 = 6609, B = 3806866, arrivals 71/71. -/
theorem cell1_arrivals :
    iter 71 3806866 = 1 ∧ iter 71 34261793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3806866 ↔ P 34261793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 128. -/
theorem cell1_meet : iter 64 3806866 = iter 64 34261793 := by
  decide +kernel
/-- Cell 2 at j = 1652: u = 7 + 1652*8 = 13223, B = 7616530, arrivals 104/96. -/
theorem cell2_arrivals :
    iter 104 7616530 = 1 ∧ iter 96 68548769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7616530 ↔ P 68548769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 7616530 = iter 103 68548769 := by
  decide +kernel
/-- Cell 3 at j = 1652: u = 11 + 1652*16 = 26443, B = 15231250, arrivals 73/127. -/
theorem cell3_arrivals :
    iter 73 15231250 = 1 ∧ iter 127 137081249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15231250 ↔ P 137081249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 126, value 2. -/
theorem cell3_meet : iter 126 15231250 = iter 126 137081249 := by
  decide +kernel
/-- Cell 4 at j = 1652: u = 19 + 1652*32 = 52883, B = 30460690, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 30460690 = 1 ∧ iter 106 274146209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30460690 ↔ P 274146209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 692. -/
theorem cell4_meet : iter 82 30460690 = iter 82 274146209 := by
  decide +kernel
/-- Cell 5 at j = 1652: u = 3 + 1652*64 = 105731, B = 60901138, arrivals 164/191. -/
theorem cell5_arrivals :
    iter 164 60901138 = 1 ∧ iter 191 548110241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60901138 ↔ P 548110241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 60901138 ≠ iter k 548110241 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1652: u = 99 + 1652*128 = 211555, B = 121855762, arrivals 119/108. -/
theorem cell6_arrivals :
    iter 119 121855762 = 1 ∧ iter 108 1096701857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121855762 ↔ P 1096701857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 121855762 ≠ iter k 1096701857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1652: u = 35 + 1652*256 = 422947, B = 243617554, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 243617554 = 1 ∧ iter 77 2192557985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243617554 ↔ P 2192557985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24389264. -/
theorem cell7_meet : iter 16 243617554 = iter 16 2192557985 := by
  decide +kernel
/-- Cell 8 at j = 1652: u = 419 + 1652*512 = 846243, B = 487436050, arrivals 186/78. -/
theorem cell8_arrivals :
    iter 186 487436050 = 1 ∧ iter 78 4386924449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487436050 ↔ P 4386924449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 185, value 2. -/
theorem cell8_meet : iter 185 487436050 = iter 185 4386924449 := by
  decide +kernel
/-- Cell 9 at j = 1652: u = 675 + 1652*1024 = 1692323, B = 974778130, arrivals 79/79. -/
theorem cell9_arrivals :
    iter 79 974778130 = 1 ∧ iter 79 8773003169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974778130 ↔ P 8773003169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 12364913. -/
theorem cell9_meet : iter 38 974778130 = iter 38 8773003169 := by
  decide +kernel
/-- Cell 10 at j = 1652: u = 163 + 1652*2048 = 3383459, B = 1948872466, arrivals 177/196. -/
theorem cell10_arrivals :
    iter 177 1948872466 = 1 ∧ iter 196 17539852193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1948872466 ↔ P 17539852193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1948872466 ≠ iter k 17539852193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1652: u = 1187 + 1652*4096 = 6767779, B = 3898240786, arrivals 178/178. -/
theorem cell11_arrivals :
    iter 178 3898240786 = 1 ∧ iter 178 35084167073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3898240786 ↔ P 35084167073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 41160683. -/
theorem cell11_meet : iter 24 3898240786 = iter 24 35084167073 := by
  decide +kernel
/-- Cell 12 at j = 1652: u = 7331 + 1652*8192 = 13540515, B = 7799336722, arrivals 114/198. -/
theorem cell12_arrivals :
    iter 114 7799336722 = 1 ∧ iter 198 70194030497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7799336722 ↔ P 70194030497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 7799336722 = iter 197 70194030497 := by
  decide +kernel
/-- Cell 13 at j = 1652: u = 3235 + 1652*16384 = 27069603, B = 15592091410, arrivals 137/210. -/
theorem cell13_arrivals :
    iter 137 15592091410 = 1 ∧ iter 210 140328822689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15592091410 ↔ P 140328822689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15592091410 ≠ iter k 140328822689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1652: u = 11427 + 1652*32768 = 54144163, B = 31187037970, arrivals 181/211. -/
theorem cell14_arrivals :
    iter 181 31187037970 = 1 ∧ iter 211 280683341729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31187037970 ↔ P 280683341729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 210, value 2. -/
theorem cell14_meet : iter 210 31187037970 = iter 210 280683341729 := by
  decide +kernel
/-- Cell 16 at j = 1652: u = 27811 + 1652*131072 = 216558755, B = 124737842962, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 124737842962 = 1 ∧ iter 194 1122640586657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124737842962 ↔ P 1122640586657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 148338803. -/
theorem cell16_meet : iter 43 124737842962 = iter 43 1122640586657 := by
  decide +kernel
/-- Cell 17 at j = 1652: u = 224419 + 1652*262144 = 433286307, B = 249572912914, arrivals 157/119. -/
theorem cell17_arrivals :
    iter 157 249572912914 = 1 ∧ iter 119 2246156216225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249572912914 ↔ P 2246156216225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 249572912914 = iter 156 2246156216225 := by
  decide +kernel
/-- Cell 18 at j = 1652: u = 93347 + 1652*524288 = 866217123, B = 498941062930, arrivals 88/150. -/
theorem cell18_arrivals :
    iter 88 498941062930 = 1 ∧ iter 150 4490469566369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498941062930 ↔ P 4490469566369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 149, value 2. -/
theorem cell18_meet : iter 149 498941062930 = iter 149 4490469566369 := by
  decide +kernel
/-- Cell 28 at j = 1652: u = 409824419 + 1652*452984832 = 748740766883, B = 431274681724690, arrivals 247/209. -/
theorem cell28_arrivals :
    iter 247 431274681724690 = 1 ∧ iter 209 3881472135522209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431274681724690 ↔ P 3881472135522209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 246, value 2. -/
theorem cell28_meet : iter 246 431274681724690 = iter 246 3881472135522209 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1652: [5, 6, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 60901138 ≠ iter k 548110241 ∧
    iter k 121855762 ≠ iter k 1096701857 ∧
    iter k 1948872466 ≠ iter k 17539852193 ∧
    iter k 15592091410 ≠ iter k 140328822689 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1652
