set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1796.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1796, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1796 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1796.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1796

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










/-- Cell 0 at j = 1796: u = 0 + 1796*2 = 3592, B = 2069074, arrivals 64/110. -/
theorem cell0_arrivals :
    iter 64 2069074 = 1 ∧ iter 110 18621665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2069074 ↔ P 18621665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 2069074 = iter 109 18621665 := by
  decide +kernel
/-- Cell 1 at j = 1796: u = 1 + 1796*4 = 7185, B = 4138642, arrivals 57/65. -/
theorem cell1_arrivals :
    iter 57 4138642 = 1 ∧ iter 65 37247777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4138642 ↔ P 37247777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 2. -/
theorem cell1_meet : iter 64 4138642 = iter 64 37247777 := by
  decide +kernel
/-- Cell 2 at j = 1796: u = 7 + 1796*8 = 14375, B = 8280082, arrivals 112/169. -/
theorem cell2_arrivals :
    iter 112 8280082 = 1 ∧ iter 169 74520737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8280082 ↔ P 74520737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8280082 ≠ iter k 74520737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1796: u = 11 + 1796*16 = 28747, B = 16558354, arrivals 197/113. -/
theorem cell3_arrivals :
    iter 197 16558354 = 1 ∧ iter 113 149025185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16558354 ↔ P 149025185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 196, value 2. -/
theorem cell3_meet : iter 196 16558354 = iter 196 149025185 := by
  decide +kernel
/-- Cell 4 at j = 1796: u = 19 + 1796*32 = 57491, B = 33114898, arrivals 106/106. -/
theorem cell4_arrivals :
    iter 106 33114898 = 1 ∧ iter 106 298034081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33114898 ↔ P 298034081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 2097920. -/
theorem cell4_meet : iter 23 33114898 = iter 23 298034081 := by
  decide +kernel
/-- Cell 5 at j = 1796: u = 3 + 1796*64 = 114947, B = 66209554, arrivals 115/210. -/
theorem cell5_arrivals :
    iter 115 66209554 = 1 ∧ iter 210 595885985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66209554 ↔ P 595885985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 66209554 ≠ iter k 595885985 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1796: u = 99 + 1796*128 = 229987, B = 132472594, arrivals 116/97. -/
theorem cell6_arrivals :
    iter 116 132472594 = 1 ∧ iter 97 1192253345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132472594 ↔ P 1192253345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 132472594 ≠ iter k 1192253345 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1796: u = 35 + 1796*256 = 459811, B = 264851218, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 264851218 = 1 ∧ iter 98 2383660961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264851218 ↔ P 2383660961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26515028. -/
theorem cell7_meet : iter 16 264851218 = iter 16 2383660961 := by
  decide +kernel
/-- Cell 8 at j = 1796: u = 419 + 1796*512 = 919971, B = 529903378, arrivals 137/259. -/
theorem cell8_arrivals :
    iter 137 529903378 = 1 ∧ iter 259 4769130401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529903378 ↔ P 4769130401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 258, value 2. -/
theorem cell8_meet : iter 258 529903378 = iter 258 4769130401 := by
  decide +kernel
/-- Cell 9 at j = 1796: u = 675 + 1796*1024 = 1839779, B = 1059712786, arrivals 176/184. -/
theorem cell9_arrivals :
    iter 176 1059712786 = 1 ∧ iter 184 9537415073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059712786 ↔ P 9537415073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 183, value 2. -/
theorem cell9_meet : iter 183 1059712786 = iter 183 9537415073 := by
  decide +kernel
/-- Cell 10 at j = 1796: u = 163 + 1796*2048 = 3678371, B = 2118741778, arrivals 185/215. -/
theorem cell10_arrivals :
    iter 185 2118741778 = 1 ∧ iter 215 19068676001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2118741778 ↔ P 19068676001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 2118741778 = iter 214 19068676001 := by
  decide +kernel
/-- Cell 11 at j = 1796: u = 1187 + 1796*4096 = 7357603, B = 4237979410, arrivals 178/178. -/
theorem cell11_arrivals :
    iter 178 4237979410 = 1 ∧ iter 178 38141814689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4237979410 ↔ P 38141814689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 151024196. -/
theorem cell11_meet : iter 27 4237979410 = iter 27 38141814689 := by
  decide +kernel
/-- Cell 12 at j = 1796: u = 7331 + 1796*8192 = 14720163, B = 8478813970, arrivals 103/122. -/
theorem cell12_arrivals :
    iter 103 8478813970 = 1 ∧ iter 122 76309325729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8478813970 ↔ P 76309325729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8478813970 ≠ iter k 76309325729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1796: u = 3235 + 1796*16384 = 29428899, B = 16951045906, arrivals 180/180. -/
theorem cell13_arrivals :
    iter 180 16951045906 = 1 ∧ iter 180 152559413153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16951045906 ↔ P 152559413153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 95, value 11378. -/
theorem cell13_meet : iter 95 16951045906 = iter 95 152559413153 := by
  decide +kernel
/-- Cell 14 at j = 1796: u = 11427 + 1796*32768 = 58862755, B = 33904946962, arrivals 181/227. -/
theorem cell14_arrivals :
    iter 181 33904946962 = 1 ∧ iter 227 305144522657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33904946962 ↔ P 305144522657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 33904946962 = iter 226 305144522657 := by
  decide +kernel
/-- Cell 16 at j = 1796: u = 27811 + 1796*131072 = 235433123, B = 135609478930, arrivals 183/107. -/
theorem cell16_arrivals :
    iter 183 135609478930 = 1 ∧ iter 107 1220485310369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135609478930 ↔ P 1220485310369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 135609478930 = iter 182 1220485310369 := by
  decide +kernel
/-- Cell 17 at j = 1796: u = 224419 + 1796*262144 = 471035043, B = 271316184850, arrivals 230/211. -/
theorem cell17_arrivals :
    iter 230 271316184850 = 1 ∧ iter 211 2441845663649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271316184850 ↔ P 2441845663649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 271316184850 ≠ iter k 2441845663649 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1796: u = 93347 + 1796*524288 = 941714595, B = 542427606802, arrivals 147/147. -/
theorem cell18_arrivals :
    iter 147 542427606802 = 1 ∧ iter 147 4881848461217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542427606802 ↔ P 4881848461217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 254837468. -/
theorem cell18_meet : iter 38 542427606802 = iter 38 4881848461217 := by
  decide +kernel
/-- Cell 28 at j = 1796: u = 409824419 + 1796*452984832 = 813970582691, B = 468847055630098, arrivals 190/320. -/
theorem cell28_arrivals :
    iter 190 468847055630098 = 1 ∧ iter 320 4219623500670881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468847055630098 ↔ P 4219623500670881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 319, value 2. -/
theorem cell28_meet : iter 319 468847055630098 = iter 319 4219623500670881 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1796: [2, 5, 6, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8280082 ≠ iter k 74520737 ∧
    iter k 66209554 ≠ iter k 595885985 ∧
    iter k 132472594 ≠ iter k 1192253345 ∧
    iter k 8478813970 ≠ iter k 76309325729 ∧
    iter k 271316184850 ≠ iter k 2441845663649 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1796
