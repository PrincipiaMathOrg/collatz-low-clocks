set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3868.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3868, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3868 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3868.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3868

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










/-- Cell 0 at j = 3868: u = 0 + 3868*2 = 7736, B = 4456018, arrivals 65/100. -/
theorem cell0_arrivals :
    iter 65 4456018 = 1 ∧ iter 100 40104161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4456018 ↔ P 40104161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4456018 ≠ iter k 40104161 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3868: u = 1 + 3868*4 = 15473, B = 8912530, arrivals 63/193. -/
theorem cell1_arrivals :
    iter 63 8912530 = 1 ∧ iter 193 80212769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8912530 ↔ P 80212769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 192, value 2. -/
theorem cell1_meet : iter 192 8912530 = iter 192 80212769 := by
  decide +kernel
/-- Cell 2 at j = 3868: u = 7 + 3868*8 = 30951, B = 17827858, arrivals 83/121. -/
theorem cell2_arrivals :
    iter 83 17827858 = 1 ∧ iter 121 160450721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17827858 ↔ P 160450721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 120, value 2. -/
theorem cell2_meet : iter 120 17827858 = iter 120 160450721 := by
  decide +kernel
/-- Cell 3 at j = 3868: u = 11 + 3868*16 = 61899, B = 35653906, arrivals 187/130. -/
theorem cell3_arrivals :
    iter 187 35653906 = 1 ∧ iter 130 320885153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35653906 ↔ P 320885153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35653906 ≠ iter k 320885153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3868: u = 19 + 3868*32 = 123795, B = 71306002, arrivals 66/207. -/
theorem cell4_arrivals :
    iter 66 71306002 = 1 ∧ iter 207 641754017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71306002 ↔ P 641754017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 71306002 ≠ iter k 641754017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3868: u = 3 + 3868*64 = 247555, B = 142591762, arrivals 132/86. -/
theorem cell5_arrivals :
    iter 132 142591762 = 1 ∧ iter 86 1283325857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142591762 ↔ P 1283325857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 142591762 = iter 131 1283325857 := by
  decide +kernel
/-- Cell 6 at j = 3868: u = 99 + 3868*128 = 495203, B = 285237010, arrivals 114/201. -/
theorem cell6_arrivals :
    iter 114 285237010 = 1 ∧ iter 201 2567133089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285237010 ↔ P 2567133089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 285237010 ≠ iter k 2567133089 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3868: u = 35 + 3868*256 = 990243, B = 570380050, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 570380050 = 1 ∧ iter 72 5133420449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570380050 ↔ P 5133420449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57102410. -/
theorem cell7_meet : iter 16 570380050 = iter 16 5133420449 := by
  decide +kernel
/-- Cell 8 at j = 3868: u = 419 + 3868*512 = 1980835, B = 1140961042, arrivals 127/116. -/
theorem cell8_arrivals :
    iter 127 1140961042 = 1 ∧ iter 116 10268649377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1140961042 ↔ P 10268649377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1140961042 ≠ iter k 10268649377 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3868: u = 675 + 3868*1024 = 3961507, B = 2281828114, arrivals 74/155. -/
theorem cell9_arrivals :
    iter 74 2281828114 = 1 ∧ iter 155 20536453025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2281828114 ↔ P 20536453025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2281828114 ≠ iter k 20536453025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3868: u = 163 + 3868*2048 = 7921827, B = 4562972434, arrivals 156/137. -/
theorem cell10_arrivals :
    iter 156 4562972434 = 1 ∧ iter 137 41066751905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4562972434 ↔ P 41066751905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4562972434 ≠ iter k 41066751905 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3868: u = 1187 + 3868*4096 = 15844515, B = 9126440722, arrivals 111/187. -/
theorem cell11_arrivals :
    iter 111 9126440722 = 1 ∧ iter 187 82137966497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9126440722 ↔ P 82137966497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 186, value 2. -/
theorem cell11_meet : iter 186 9126440722 = iter 186 82137966497 := by
  decide +kernel
/-- Cell 12 at j = 3868: u = 7331 + 3868*8192 = 31693987, B = 18255736594, arrivals 93/215. -/
theorem cell12_arrivals :
    iter 93 18255736594 = 1 ∧ iter 215 164301629345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18255736594 ↔ P 164301629345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 18255736594 = iter 214 164301629345 := by
  decide +kernel
/-- Cell 13 at j = 3868: u = 3235 + 3868*16384 = 63376547, B = 36504891154, arrivals 235/235. -/
theorem cell13_arrivals :
    iter 235 36504891154 = 1 ∧ iter 235 328544020385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36504891154 ↔ P 328544020385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 49, value 494487308. -/
theorem cell13_meet : iter 49 36504891154 = iter 49 328544020385 := by
  decide +kernel
/-- Cell 14 at j = 3868: u = 11427 + 3868*32768 = 126758051, B = 73012637458, arrivals 114/133. -/
theorem cell14_arrivals :
    iter 114 73012637458 = 1 ∧ iter 133 657113737121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73012637458 ↔ P 657113737121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73012637458 ≠ iter k 657113737121 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3868: u = 27811 + 3868*131072 = 507014307, B = 292040240914, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 292040240914 = 1 ∧ iter 192 2628362168225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292040240914 ↔ P 2628362168225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 731750321. -/
theorem cell16_meet : iter 34 292040240914 = iter 34 2628362168225 := by
  decide +kernel
/-- Cell 17 at j = 3868: u = 224419 + 3868*262144 = 1014197411, B = 584177708818, arrivals 98/220. -/
theorem cell17_arrivals :
    iter 98 584177708818 = 1 ∧ iter 220 5257599379361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584177708818 ↔ P 5257599379361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 584177708818 = iter 219 5257599379361 := by
  decide +kernel
/-- Cell 18 at j = 3868: u = 93347 + 3868*524288 = 2028039331, B = 1168150654738, arrivals 113/164. -/
theorem cell18_arrivals :
    iter 113 1168150654738 = 1 ∧ iter 164 10513355892641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1168150654738 ↔ P 10513355892641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1168150654738 ≠ iter k 10513355892641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3868: u = 409824419 + 3868*452984832 = 1752555154595, B = 1009471769046802, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 1009471769046802 = 1 ∧ iter 226 9085245921421217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009471769046802 ↔ P 9085245921421217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 157, value 125. -/
theorem cell28_meet : iter 157 1009471769046802 = iter 157 9085245921421217 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3868: [0, 3, 4, 6, 8, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4456018 ≠ iter k 40104161 ∧
    iter k 35653906 ≠ iter k 320885153 ∧
    iter k 71306002 ≠ iter k 641754017 ∧
    iter k 285237010 ≠ iter k 2567133089 ∧
    iter k 1140961042 ≠ iter k 10268649377 ∧
    iter k 2281828114 ≠ iter k 20536453025 ∧
    iter k 4562972434 ≠ iter k 41066751905 ∧
    iter k 73012637458 ≠ iter k 657113737121 ∧
    iter k 1168150654738 ≠ iter k 10513355892641 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3868
