set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1810.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1810, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1810 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1810.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1810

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










/-- Cell 0 at j = 1810: u = 0 + 1810*2 = 3620, B = 2085202, arrivals 175/75. -/
theorem cell0_arrivals :
    iter 175 2085202 = 1 ∧ iter 75 18766817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2085202 ↔ P 18766817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 174, value 2. -/
theorem cell0_meet : iter 174 2085202 = iter 174 18766817 := by
  decide +kernel
/-- Cell 1 at j = 1810: u = 1 + 1810*4 = 7241, B = 4170898, arrivals 119/119. -/
theorem cell1_arrivals :
    iter 119 4170898 = 1 ∧ iter 119 37538081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4170898 ↔ P 37538081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 52, value 21188. -/
theorem cell1_meet : iter 52 4170898 = iter 52 37538081 := by
  decide +kernel
/-- Cell 2 at j = 1810: u = 7 + 1810*8 = 14487, B = 8344594, arrivals 74/139. -/
theorem cell2_arrivals :
    iter 74 8344594 = 1 ∧ iter 139 75101345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8344594 ↔ P 75101345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8344594 ≠ iter k 75101345 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1810: u = 11 + 1810*16 = 28971, B = 16687378, arrivals 78/140. -/
theorem cell3_arrivals :
    iter 78 16687378 = 1 ∧ iter 140 150186401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16687378 ↔ P 150186401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 16687378 = iter 139 150186401 := by
  decide +kernel
/-- Cell 4 at j = 1810: u = 19 + 1810*32 = 57939, B = 33372946, arrivals 114/79. -/
theorem cell4_arrivals :
    iter 114 33372946 = 1 ∧ iter 79 300356513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33372946 ↔ P 300356513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33372946 ≠ iter k 300356513 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1810: u = 3 + 1810*64 = 115843, B = 66725650, arrivals 142/134. -/
theorem cell5_arrivals :
    iter 142 66725650 = 1 ∧ iter 134 600530849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66725650 ↔ P 600530849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 141, value 2. -/
theorem cell5_meet : iter 141 66725650 = iter 141 600530849 := by
  decide +kernel
/-- Cell 6 at j = 1810: u = 99 + 1810*128 = 231779, B = 133504786, arrivals 124/97. -/
theorem cell6_arrivals :
    iter 124 133504786 = 1 ∧ iter 97 1201543073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133504786 ↔ P 1201543073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 133504786 ≠ iter k 1201543073 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1810: u = 35 + 1810*256 = 463395, B = 266915602, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 266915602 = 1 ∧ iter 144 2402240417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266915602 ↔ P 2402240417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 173. -/
theorem cell7_meet : iter 122 266915602 = iter 122 2402240417 := by
  decide +kernel
/-- Cell 8 at j = 1810: u = 419 + 1810*512 = 927139, B = 534032146, arrivals 175/175. -/
theorem cell8_arrivals :
    iter 175 534032146 = 1 ∧ iter 175 4806289313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534032146 ↔ P 4806289313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 90219683. -/
theorem cell8_meet : iter 20 534032146 = iter 20 4806289313 := by
  decide +kernel
/-- Cell 9 at j = 1810: u = 675 + 1810*1024 = 1854115, B = 1067970322, arrivals 146/65. -/
theorem cell9_arrivals :
    iter 146 1067970322 = 1 ∧ iter 65 9611732897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1067970322 ↔ P 9611732897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1067970322 ≠ iter k 9611732897 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1810: u = 163 + 1810*2048 = 3707043, B = 2135256850, arrivals 131/131. -/
theorem cell10_arrivals :
    iter 131 2135256850 = 1 ∧ iter 131 19217311649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2135256850 ↔ P 19217311649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 102, value 911. -/
theorem cell10_meet : iter 102 2135256850 = iter 102 19217311649 := by
  decide +kernel
/-- Cell 11 at j = 1810: u = 1187 + 1810*4096 = 7414947, B = 4271009554, arrivals 224/224. -/
theorem cell11_arrivals :
    iter 224 4271009554 = 1 ∧ iter 224 38439085985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4271009554 ↔ P 38439085985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 138, value 830. -/
theorem cell11_meet : iter 138 4271009554 = iter 138 38439085985 := by
  decide +kernel
/-- Cell 12 at j = 1810: u = 7331 + 1810*8192 = 14834851, B = 8544874258, arrivals 179/179. -/
theorem cell12_arrivals :
    iter 179 8544874258 = 1 ∧ iter 179 76903868321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8544874258 ↔ P 76903868321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 19291169. -/
theorem cell12_meet : iter 50 8544874258 = iter 50 76903868321 := by
  decide +kernel
/-- Cell 13 at j = 1810: u = 3235 + 1810*16384 = 29658275, B = 17083166482, arrivals 134/134. -/
theorem cell13_arrivals :
    iter 134 17083166482 = 1 ∧ iter 134 153748498337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17083166482 ↔ P 153748498337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 48, value 51423302. -/
theorem cell13_meet : iter 48 17083166482 = iter 48 153748498337 := by
  decide +kernel
/-- Cell 14 at j = 1810: u = 11427 + 1810*32768 = 59321507, B = 34169188114, arrivals 105/151. -/
theorem cell14_arrivals :
    iter 105 34169188114 = 1 ∧ iter 151 307522693025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34169188114 ↔ P 307522693025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 34169188114 = iter 150 307522693025 := by
  decide +kernel
/-- Cell 16 at j = 1810: u = 27811 + 1810*131072 = 237268131, B = 136666443538, arrivals 221/221. -/
theorem cell16_arrivals :
    iter 221 136666443538 = 1 ∧ iter 221 1229997991841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136666443538 ↔ P 1229997991841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 342438131. -/
theorem cell16_meet : iter 34 136666443538 = iter 34 1229997991841 := by
  decide +kernel
/-- Cell 17 at j = 1810: u = 224419 + 1810*262144 = 474705059, B = 273430114066, arrivals 108/211. -/
theorem cell17_arrivals :
    iter 108 273430114066 = 1 ∧ iter 211 2460871026593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273430114066 ↔ P 2460871026593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 273430114066 ≠ iter k 2460871026593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1810: u = 93347 + 1810*524288 = 949054627, B = 546655465234, arrivals 123/269. -/
theorem cell18_arrivals :
    iter 123 546655465234 = 1 ∧ iter 269 4919899187105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546655465234 ↔ P 4919899187105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 268, value 2. -/
theorem cell18_meet : iter 268 546655465234 = iter 268 4919899187105 := by
  decide +kernel
/-- Cell 28 at j = 1810: u = 409824419 + 1810*452984832 = 820312370339, B = 472499925315346, arrivals 247/247. -/
theorem cell28_arrivals :
    iter 247 472499925315346 = 1 ∧ iter 247 4252499327838113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472499925315346 ↔ P 4252499327838113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 55496200160. -/
theorem cell28_meet : iter 40 472499925315346 = iter 40 4252499327838113 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1810: [2, 4, 6, 9, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8344594 ≠ iter k 75101345 ∧
    iter k 33372946 ≠ iter k 300356513 ∧
    iter k 133504786 ≠ iter k 1201543073 ∧
    iter k 1067970322 ≠ iter k 9611732897 ∧
    iter k 273430114066 ≠ iter k 2460871026593 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1810
