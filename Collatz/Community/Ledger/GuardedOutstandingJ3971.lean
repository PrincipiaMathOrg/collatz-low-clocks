set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3971.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3971, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3971 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3971.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3971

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










/-- Cell 0 at j = 3971: u = 0 + 3971*2 = 7942, B = 4574674, arrivals 57/111. -/
theorem cell0_arrivals :
    iter 57 4574674 = 1 ∧ iter 111 41172065 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4574674 ↔ P 41172065 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 4574674 = iter 110 41172065 := by
  decide +kernel
/-- Cell 1 at j = 3971: u = 1 + 3971*4 = 15885, B = 9149842, arrivals 82/82. -/
theorem cell1_arrivals :
    iter 82 9149842 = 1 ∧ iter 82 82348577 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9149842 ↔ P 82348577 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 23, value 193223. -/
theorem cell1_meet : iter 23 9149842 = iter 23 82348577 := by
  decide +kernel
/-- Cell 2 at j = 3971: u = 7 + 3971*8 = 31775, B = 18302482, arrivals 159/232. -/
theorem cell2_arrivals :
    iter 159 18302482 = 1 ∧ iter 232 164722337 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18302482 ↔ P 164722337 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18302482 ≠ iter k 164722337 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3971: u = 11 + 3971*16 = 63547, B = 36603154, arrivals 141/160. -/
theorem cell3_arrivals :
    iter 141 36603154 = 1 ∧ iter 160 329428385 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36603154 ↔ P 329428385 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36603154 ≠ iter k 329428385 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3971: u = 19 + 3971*32 = 127091, B = 73204498, arrivals 93/234. -/
theorem cell4_arrivals :
    iter 93 73204498 = 1 ∧ iter 234 658840481 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73204498 ↔ P 658840481 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73204498 ≠ iter k 658840481 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3971: u = 3 + 3971*64 = 254147, B = 146388754, arrivals 116/227. -/
theorem cell5_arrivals :
    iter 116 146388754 = 1 ∧ iter 227 1317498785 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146388754 ↔ P 1317498785 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 146388754 ≠ iter k 1317498785 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3971: u = 99 + 3971*128 = 508387, B = 292830994, arrivals 95/95. -/
theorem cell6_arrivals :
    iter 95 292830994 = 1 ∧ iter 95 2635478945 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292830994 ↔ P 2635478945 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 93917657. -/
theorem cell6_meet : iter 27 292830994 = iter 27 2635478945 := by
  decide +kernel
/-- Cell 7 at j = 3971: u = 35 + 3971*256 = 1016611, B = 585568018, arrivals 118/96. -/
theorem cell7_arrivals :
    iter 118 585568018 = 1 ∧ iter 96 5270112161 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585568018 ↔ P 5270112161 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 117, value 2. -/
theorem cell7_meet : iter 117 585568018 = iter 117 5270112161 := by
  decide +kernel
/-- Cell 8 at j = 3971: u = 419 + 3971*512 = 2033571, B = 1171336978, arrivals 89/238. -/
theorem cell8_arrivals :
    iter 89 1171336978 = 1 ∧ iter 238 10542032801 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171336978 ↔ P 10542032801 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1171336978 ≠ iter k 10542032801 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3971: u = 675 + 3971*1024 = 4066979, B = 2342579986, arrivals 98/136. -/
theorem cell9_arrivals :
    iter 98 2342579986 = 1 ∧ iter 136 21083219873 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2342579986 ↔ P 21083219873 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 135, value 2. -/
theorem cell9_meet : iter 135 2342579986 = iter 135 21083219873 := by
  decide +kernel
/-- Cell 10 at j = 3971: u = 163 + 3971*2048 = 8132771, B = 4684476178, arrivals 156/137. -/
theorem cell10_arrivals :
    iter 156 4684476178 = 1 ∧ iter 137 42160285601 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4684476178 ↔ P 42160285601 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4684476178 ≠ iter k 42160285601 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3971: u = 1187 + 3971*4096 = 16266403, B = 9369448210, arrivals 176/222. -/
theorem cell11_arrivals :
    iter 176 9369448210 = 1 ∧ iter 222 84325033889 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9369448210 ↔ P 84325033889 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 9369448210 = iter 221 84325033889 := by
  decide +kernel
/-- Cell 12 at j = 3971: u = 7331 + 3971*8192 = 32537763, B = 18741751570, arrivals 139/139. -/
theorem cell12_arrivals :
    iter 139 18741751570 = 1 ∧ iter 139 168675764129 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18741751570 ↔ P 168675764129 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 36, value 35220188. -/
theorem cell12_meet : iter 36 18741751570 = iter 36 168675764129 := by
  decide +kernel
/-- Cell 13 at j = 3971: u = 3235 + 3971*16384 = 65064099, B = 37476921106, arrivals 124/124. -/
theorem cell13_arrivals :
    iter 124 37476921106 = 1 ∧ iter 124 337292289953 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37476921106 ↔ P 337292289953 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 58, value 722812349. -/
theorem cell13_meet : iter 58 37476921106 = iter 58 337292289953 := by
  decide +kernel
/-- Cell 14 at j = 3971: u = 11427 + 3971*32768 = 130133155, B = 74956697362, arrivals 125/198. -/
theorem cell14_arrivals :
    iter 125 74956697362 = 1 ∧ iter 198 674610276257 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74956697362 ↔ P 674610276257 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74956697362 ≠ iter k 674610276257 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3971: u = 27811 + 3971*131072 = 520514723, B = 299816480530, arrivals 189/284. -/
theorem cell16_arrivals :
    iter 189 299816480530 = 1 ∧ iter 284 2698348324769 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299816480530 ↔ P 2698348324769 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 299816480530 ≠ iter k 2698348324769 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3971: u = 224419 + 3971*262144 = 1041198243, B = 599730188050, arrivals 174/247. -/
theorem cell17_arrivals :
    iter 174 599730188050 = 1 ∧ iter 247 5397571692449 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599730188050 ↔ P 5397571692449 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 599730188050 ≠ iter k 5397571692449 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3971: u = 93347 + 3971*524288 = 2082040995, B = 1199255613202, arrivals 286/229. -/
theorem cell18_arrivals :
    iter 286 1199255613202 = 1 ∧ iter 229 10793300518817 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199255613202 ↔ P 10793300518817 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1199255613202 ≠ iter k 10793300518817 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3971: u = 409824419 + 3971*452984832 = 1799212592291, B = 1036346453159698, arrivals 180/245. -/
theorem cell28_arrivals :
    iter 180 1036346453159698 = 1 ∧ iter 245 9327118078437281 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1036346453159698 ↔ P 9327118078437281 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1036346453159698 ≠ iter k 9327118078437281 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3971: [2, 3, 4, 5, 8, 10, 14, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18302482 ≠ iter k 164722337 ∧
    iter k 36603154 ≠ iter k 329428385 ∧
    iter k 73204498 ≠ iter k 658840481 ∧
    iter k 146388754 ≠ iter k 1317498785 ∧
    iter k 1171336978 ≠ iter k 10542032801 ∧
    iter k 4684476178 ≠ iter k 42160285601 ∧
    iter k 74956697362 ≠ iter k 674610276257 ∧
    iter k 299816480530 ≠ iter k 2698348324769 ∧
    iter k 599730188050 ≠ iter k 5397571692449 ∧
    iter k 1199255613202 ≠ iter k 10793300518817 ∧
    iter k 1036346453159698 ≠ iter k 9327118078437281 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3971
