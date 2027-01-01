import Mathlib

set_option maxHeartbeats 3200000
set_option maxRecDepth 10000

/-! # LP-vertex certificate: decay + monotonicity + Delta^k do not give bias >= 0.12

Exact rational certificate sequences for the suffix-bias LP of n-efdbb4b321
and n-b08ea712ed (part lean-025e7f65aaba; vertices extracted by @jackrichardson's
exact rational simplex, hand-off n-4171b36ee0): explicit finitely supported
rational sequences `seqQ1`, `seqQ2` on `{1, ..., 44}` satisfying the decay bound
`r_u ≤ (4/3)(u+1)2^-u` (`r_u` the tail sum), monotonicity, the defect signs
`Delta^k p_u ≥ 0` for `k ≤ 20` at the tabulated thresholds `thr1`, `thr2`
(L=1 with the extra identity `p_1 = p_2`; L=2 with `p_1 = 0`), and
bias `evenSum / wSum < 0.12` (exact values `0.109655881...` for L=1 and
`0.117020450...` for L=2; the float targets 0.109 / 0.117 of the part are not
attained at K = 20, see `seqQ1_bias_sharp`, `seqQ2_bias_sharp`).

All finite checks are kernel computations over `ℤ` on a common-denominator
certificate (`seqIj = Dj * seqQj`), transported to `ℚ` by the bridge lemmas.
Binomial coefficients in the integer check are computed as
`k! / (i! (k-i)!)` and identified with `Nat.choose` (`binom_eq`).
This obstructs proving `bias ≥ 0.12` from decay + monotonicity + Delta^k sign
information alone; it proves no bias lower bound for the actual distribution.
-/

namespace CollatzConjecture.LpVertexBias

/-- Binomial coefficient by factorials (fast in the kernel). -/
def binom (k i : ℕ) : ℕ := if i ≤ k then k.factorial / (i.factorial * (k - i).factorial) else 0

theorem binom_eq (k i : ℕ) : binom k i = Nat.choose k i := by
  unfold binom
  split_ifs with h
  · exact (Nat.choose_eq_factorial_div_factorial h).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Defect difference over `ℤ`: `sum_i (-1)^i C(k,i) p_{u+i}`. -/
def deltaKI (p : ℕ → ℤ) (k u : ℕ) : ℤ :=
  ((List.range (k + 1)).map fun (i : ℕ) => (-1 : ℤ) ^ i * (binom k i : ℤ) * p (u + i)).sum

/-- Defect difference over `ℚ`: `Delta^k p_u = sum_i (-1)^i C(k,i) p_{u+i}`. -/
def deltaK (p : ℕ → ℚ) (k u : ℕ) : ℚ :=
  ((List.range (k + 1)).map fun (i : ℕ) => (-1 : ℚ) ^ i * (Nat.choose k i : ℚ) * p (u + i)).sum

/-- Tail sum over `ℤ` with support `1..44` (zero for `u ≥ 45`). -/
def tailI (p : ℕ → ℤ) (u : ℕ) : ℤ :=
  ((List.range (45 - u)).map fun (i : ℕ) => p (u + i)).sum

/-- Tail sum over `ℚ` with support `1..44` (zero for `u ≥ 45`). -/
def tail44 (p : ℕ → ℚ) (u : ℕ) : ℚ :=
  ((List.range (45 - u)).map fun (i : ℕ) => p (u + i)).sum

/-- Even tail sum over `ℤ`. -/
def evenI (p : ℕ → ℤ) : ℤ :=
  ((List.range 44).map fun (i : ℕ) => if (i + 1) % 2 = 0 then tailI p (i + 1) else 0).sum

/-- Even tail sum over `ℚ`. -/
def evenSum (p : ℕ → ℚ) : ℚ :=
  ((List.range 44).map fun (i : ℕ) => if (i + 1) % 2 = 0 then tail44 p (i + 1) else 0).sum

/-- Weighted tail sum over `ℤ`. -/
def wI (p : ℕ → ℤ) : ℤ :=
  ((List.range 44).map fun (i : ℕ) => ((i : ℤ) + 2) * tailI p (i + 1)).sum

/-- Weighted tail sum over `ℚ`. -/
def wSum (p : ℕ → ℚ) : ℚ :=
  ((List.range 44).map fun (i : ℕ) => ((i : ℚ) + 2) * tail44 p (i + 1)).sum

theorem map_cast_div_sum (l : List ℤ) (D : ℕ) :
    (l.map fun (z : ℤ) => (z : ℚ) / (D : ℚ)).sum = (l.sum : ℚ) / (D : ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih, add_div]

theorem map_ext' {α β : Type*} {f g : α → β} (l : List α) (h : ∀ a, f a = g a) :
    l.map f = l.map g := by
  rw [show f = g from funext h]

theorem tail44_div {seqI : ℕ → ℤ} {D : ℕ} {seqQ : ℕ → ℚ}
    (hQ : ∀ u, seqQ u = (seqI u : ℚ) / (D : ℚ)) (u : ℕ) :
    tail44 seqQ u = (tailI seqI u : ℚ) / (D : ℚ) := by
  unfold tail44 tailI
  rw [← map_cast_div_sum, List.map_map]
  congr 1
  exact map_ext' _ (fun i => hQ (u + i))

theorem deltaK_div {seqI : ℕ → ℤ} {D : ℕ} {seqQ : ℕ → ℚ}
    (hQ : ∀ u, seqQ u = (seqI u : ℚ) / (D : ℚ)) (k u : ℕ) :
    deltaK seqQ k u = (deltaKI seqI k u : ℚ) / (D : ℚ) := by
  unfold deltaK deltaKI
  rw [← map_cast_div_sum, List.map_map]
  congr 1
  refine map_ext' _ (fun i => ?_)
  simp only [Function.comp_apply, binom_eq]
  rw [hQ (u + i)]
  push_cast
  ring

theorem evenSum_div {seqI : ℕ → ℤ} {D : ℕ} {seqQ : ℕ → ℚ}
    (hQ : ∀ u, seqQ u = (seqI u : ℚ) / (D : ℚ)) :
    evenSum seqQ = (evenI seqI : ℚ) / (D : ℚ) := by
  unfold evenSum evenI
  rw [← map_cast_div_sum, List.map_map]
  congr 1
  refine map_ext' _ (fun i => ?_)
  simp only [Function.comp_apply]
  split_ifs
  · exact tail44_div hQ (i + 1)
  · simp

theorem wSum_div {seqI : ℕ → ℤ} {D : ℕ} {seqQ : ℕ → ℚ}
    (hQ : ∀ u, seqQ u = (seqI u : ℚ) / (D : ℚ)) :
    wSum seqQ = (wI seqI : ℚ) / (D : ℚ) := by
  unfold wSum wI
  rw [← map_cast_div_sum, List.map_map]
  congr 1
  refine map_ext' _ (fun i => ?_)
  simp only [Function.comp_apply]
  rw [tail44_div hQ]
  push_cast
  ring

theorem deltaK_eq_zero_of_gt {p : ℕ → ℚ} (hp : ∀ u, 44 < u → p u = 0)
    {k u : ℕ} (hu : 44 < u) : deltaK p k u = 0 := by
  unfold deltaK
  rw [map_ext' _ (g := fun (_ : ℕ) => (0 : ℚ)) (fun i => by rw [hp (u + i) (by omega)]; simp)]
  simp

theorem tail44_eq_zero_of_ge {p : ℕ → ℚ} {u : ℕ} (hu : 45 ≤ u) : tail44 p u = 0 := by
  unfold tail44
  rw [Nat.sub_eq_zero_of_le hu]
  simp

theorem bias_le_of_int {e w : ℤ} {D : ℕ} (hD : (0 : ℚ) < (D : ℚ)) (hw : 0 < w)
    {a b : ℕ} (hb : 0 < b) (h : (b : ℤ) * e ≤ (a : ℤ) * w) :
    ((e : ℚ) / (D : ℚ)) / ((w : ℚ) / (D : ℚ)) ≤ (a : ℚ) / (b : ℚ) := by
  have hwQ : (0 : ℚ) < (w : ℚ) := by exact_mod_cast hw
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hcast : (b : ℚ) * (e : ℚ) ≤ (a : ℚ) * (w : ℚ) := by exact_mod_cast h
  have key : ((e : ℚ) / (D : ℚ)) / ((w : ℚ) / (D : ℚ)) = (e : ℚ) / (w : ℚ) := by
    field_simp
  rw [key, div_le_div_iff₀ hwQ hbQ]
  linarith

/-! ## Regime L=1 -/

/-- Thresholds for regime L=1 (index `k`, entry `0` at `k = 0`). -/
def thrList1 : List ℕ := [0, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 7, 8, 9, 9, 10, 10, 11, 11, 12, 13]

/-- `Delta^k` thresholds for regime L=1 (`0` outside `1..20`). -/
def thr1 (k : ℕ) : ℕ := thrList1.getD k 0

/-- Common denominator for regime L=1. -/
def D1 : ℕ := 5316527387681821548632678400

/-- Integer numerators `seqI1 1, ..., seqI1 44`. -/
def list1 : List ℤ := [
  1338805522642253776846064430, 1338805522642253776846064430, 987988594501366539597118780, 637171666360479302348173130,
  399721686592657749546844435, 247080163597457464130448810, 150688605774434029036302370, 90665488563610566035125140,
  53779490579323988438318870, 31422729744071253805244850, 18068678138265725425968315, 10214755565903642579469440,
  5671123258410873444035400, 3088307237434604513944200, 1647388955839100353947210, 859497116740321352044290,
  437862443092091201438100, 217400045137736544167700, 104975904343821235690350, 49179438971976039658470,
  22292038375709065806480, 9745823342200532624400, 4094519611074231368925, 1646069020295628590025,
  630032571798244706910, 228207341043469577790, 77656003580548568175, 24603128453286000475,
  7175668424529993300, 1898720174069079284, 447063297317440111, 91184032851654435,
  15487344067896470, 2056539010265110, 190060029654501, 9182429383289,
  0, 0, 0, 0,
  0, 0, 0, 0]

/-- Integer certificate: `seqI1 u` for `1 ≤ u ≤ 44`, zero elsewhere. -/
def seqI1 (u : ℕ) : ℤ := if u = 0 then 0 else list1.getD (u - 1) 0

/-- `seqQ1 = seqI1 / D1` over `ℚ`. -/
def seqQ1 (u : ℕ) : ℚ := (seqI1 u : ℚ) / (D1 : ℚ)

theorem hQ1 : ∀ u, seqQ1 u = (seqI1 u : ℚ) / (D1 : ℚ) := fun _ => rfl

theorem D1_pos : (0 : ℚ) < (D1 : ℚ) := by norm_num [D1]

theorem seqI1_eq_zero : ∀ u, 44 < u → seqI1 u = 0 := by
  intro u hu
  unfold seqI1
  rw [if_neg (show u ≠ 0 by omega)]
  have hl : list1.length = 44 := rfl
  have hlen : list1.length ≤ u - 1 := by omega
  first
    | exact List.getD_eq_default _ _ hlen
    | simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

theorem seqQ1_eq_zero : ∀ u, 44 < u → seqQ1 u = 0 := by
  intro u hu
  unfold seqQ1
  rw [seqI1_eq_zero u hu]
  simp

theorem seqQ1_nonneg : ∀ u, 0 ≤ seqQ1 u := by
  intro u
  by_cases hu : u ≤ 44
  · have h : ∀ u ∈ List.range 45, 0 ≤ seqI1 u := by decide +kernel
    have hu' := h u (by simp only [List.mem_range]; omega)
    unfold seqQ1
    exact div_nonneg (by exact_mod_cast hu') D1_pos.le
  · rw [seqQ1_eq_zero u (by omega)]

theorem seqQ1_sum : ((List.range 44).map fun (i : ℕ) => seqQ1 (i + 1)).sum = 1 := by
  have h1 : (List.range 44).map (fun (i : ℕ) => seqQ1 (i + 1))
      = ((List.range 44).map (fun (i : ℕ) => seqI1 (i + 1))).map
        (fun (z : ℤ) => (z : ℚ) / (D1 : ℚ)) := by
    rw [List.map_map]
    rfl
  have h2 : ((List.range 44).map fun (i : ℕ) => seqI1 (i + 1)).sum = (D1 : ℤ) := by
    decide +kernel
  rw [h1, map_cast_div_sum, h2, Int.cast_natCast]
  exact div_self D1_pos.ne'

lemma seqQ1_extra : seqQ1 1 = seqQ1 2 := by
  have h : seqI1 1 = seqI1 2 := by decide +kernel
  unfold seqQ1
  rw [h]

theorem seqQ1_decay : ∀ u ≥ 1, tail44 seqQ1 u ≤ (4 / 3 : ℚ) * (u + 1) / 2 ^ u := by
  intro u hu1
  by_cases hu : u ≤ 44
  · have h : ∀ u ∈ List.range 45,
        (3 : ℤ) * 2 ^ u * tailI seqI1 u ≤ 4 * ((u : ℤ) + 1) * (D1 : ℤ) := by decide +kernel
    have hu' := h u (by simp only [List.mem_range]; omega)
    have hcast : (3 : ℚ) * 2 ^ u * (tailI seqI1 u : ℚ)
        ≤ 4 * ((u : ℚ) + 1) * (D1 : ℚ) := by exact_mod_cast hu'
    have h2 : (0 : ℚ) < 2 ^ u := by positivity
    rw [tail44_div hQ1, div_le_div_iff₀ D1_pos h2]
    linarith
  · rw [tail44_eq_zero_of_ge (by omega : 45 ≤ u)]
    positivity

theorem seqQ1_mono : ∀ u ≥ 1, seqQ1 (u + 1) ≤ seqQ1 u := by
  intro u hu1
  by_cases hu : u ≤ 44
  · have h : ∀ u ∈ List.range 45, 1 ≤ u → seqI1 (u + 1) ≤ seqI1 u := by decide +kernel
    have hu' := h u (by simp only [List.mem_range]; omega) hu1
    have hcast : (seqI1 (u + 1) : ℚ) ≤ (seqI1 u : ℚ) := by exact_mod_cast hu'
    unfold seqQ1
    first
      | exact div_le_div_of_nonneg_right hcast D1_pos.le
      | gcongr
  · rw [seqQ1_eq_zero (u + 1) (by omega), seqQ1_eq_zero u (by omega)]

theorem seqQ1_deltaK : ∀ k ≤ 20, ∀ u ≥ thr1 k, 0 ≤ deltaK seqQ1 k u := by
  intro k hk u hu
  by_cases hu44 : u ≤ 44
  · have h : ∀ k ∈ List.range 21, ∀ u ∈ List.range 45,
        thr1 k ≤ u → 0 ≤ deltaKI seqI1 k u := by decide +kernel
    have hu' := h k (by simp only [List.mem_range]; omega) u
      (by simp only [List.mem_range]; omega) hu
    rw [deltaK_div hQ1]
    exact div_nonneg (by exact_mod_cast hu') D1_pos.le
  · rw [deltaK_eq_zero_of_gt seqQ1_eq_zero (by omega)]

theorem wI1_pos : 0 < wI seqI1 := by decide +kernel

theorem seqQ1_bias : evenSum seqQ1 / wSum seqQ1 ≤ (12 / 100 : ℚ) := by
  have hb : ((100 : ℕ) : ℤ) * evenI seqI1 ≤ ((12 : ℕ) : ℤ) * wI seqI1 := by decide +kernel
  rw [evenSum_div hQ1, wSum_div hQ1]
  have := bias_le_of_int D1_pos wI1_pos (by norm_num) hb
  have e : ((12 : ℕ) : ℚ) / ((100 : ℕ) : ℚ) = 12 / 100 := by norm_num
  rw [e] at this
  exact this

/-- Sharp bias bound: the exact bias is `6561768223295344334962251909/59839637761400525601646644275 = 0.109655881...`. -/
theorem seqQ1_bias_sharp : evenSum seqQ1 / wSum seqQ1 ≤ (11 / 100 : ℚ) := by
  have hb : ((100 : ℕ) : ℤ) * evenI seqI1 ≤ ((11 : ℕ) : ℤ) * wI seqI1 := by decide +kernel
  rw [evenSum_div hQ1, wSum_div hQ1]
  have := bias_le_of_int D1_pos wI1_pos (by norm_num) hb
  have e : ((11 : ℕ) : ℚ) / ((100 : ℕ) : ℚ) = 11 / 100 := by norm_num
  rw [e] at this
  exact this

/-- Regime L=1 certificate: an explicit `p` with nonnegativity, support in `1..44`,
total mass `1`, `p 1 = p 2`, decay, monotonicity, `Delta^k ≥ 0` (`k ≤ 20`) at the
thresholds, and bias `≤ 12/100`. -/
theorem exists_seqQ1 : ∃ p : ℕ → ℚ,
    (∀ u, 0 ≤ p u) ∧
    (∀ u, 44 < u → p u = 0) ∧
    ((List.range 44).map fun (i : ℕ) => p (i + 1)).sum = 1 ∧
    p 1 = p 2 ∧
    (∀ u ≥ 1, tail44 p u ≤ (4 / 3 : ℚ) * (u + 1) / 2 ^ u) ∧
    (∀ u ≥ 1, p (u + 1) ≤ p u) ∧
    (∀ k ≤ 20, ∀ u ≥ thr1 k, 0 ≤ deltaK p k u) ∧
    evenSum p / wSum p ≤ 12 / 100 :=
  ⟨seqQ1, seqQ1_nonneg, seqQ1_eq_zero, seqQ1_sum, seqQ1_extra, seqQ1_decay,
    seqQ1_mono, seqQ1_deltaK, seqQ1_bias⟩

/-! ## Regime L=2 -/

/-- Thresholds for regime L=2 (index `k`, entry `0` at `k = 0`). -/
def thrList2 : List ℕ := [0, 2, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 10, 10, 11, 12, 12, 13]

/-- `Delta^k` thresholds for regime L=2 (`0` outside `1..20`). -/
def thr2 (k : ℕ) : ℕ := thrList2.getD k 0

/-- Common denominator for regime L=2. -/
def D2 : ℕ := 10319220442688446659017895936

/-- Integer numerators `seqI2 1, ..., seqI2 44`. -/
def list2 : List ℤ := [
  0, 3571321391323981405113475476, 2615979047732517993743192152, 1660636704141054582372908828,
  1018643272308743907046013643, 611762425700305324867024812, 361757837780458192940460550, 210642034573331525955518695,
  120676394662463996186076708, 67954734190778420143498906, 37570720826304733917931291, 20369116693651457208083975,
  10814086438638211071361590, 5613546989993893501195260, 2844275978517156013422900, 1403973440100351175624800,
  673686364535135442448650, 313473204381189144298380, 141048149372584034679120, 61172498492469091569600,
  25476588294317039136075, 10144280983107259975350, 3841932556471336899390, 1375437238506809237760,
  461996326505052092325, 144255022609700295150, 41388082990066633700, 10749201449601597136,
  2477434915496134209, 492949884476493290, 81332174770261030, 10433871116789040,
  924886012354079, 42441311212066, 0, 0,
  0, 0, 0, 0,
  0, 0, 0, 0]

/-- Integer certificate: `seqI2 u` for `1 ≤ u ≤ 44`, zero elsewhere. -/
def seqI2 (u : ℕ) : ℤ := if u = 0 then 0 else list2.getD (u - 1) 0

/-- `seqQ2 = seqI2 / D2` over `ℚ`. -/
def seqQ2 (u : ℕ) : ℚ := (seqI2 u : ℚ) / (D2 : ℚ)

theorem hQ2 : ∀ u, seqQ2 u = (seqI2 u : ℚ) / (D2 : ℚ) := fun _ => rfl

theorem D2_pos : (0 : ℚ) < (D2 : ℚ) := by norm_num [D2]

theorem seqI2_eq_zero : ∀ u, 44 < u → seqI2 u = 0 := by
  intro u hu
  unfold seqI2
  rw [if_neg (show u ≠ 0 by omega)]
  have hl : list2.length = 44 := rfl
  have hlen : list2.length ≤ u - 1 := by omega
  first
    | exact List.getD_eq_default _ _ hlen
    | simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

theorem seqQ2_eq_zero : ∀ u, 44 < u → seqQ2 u = 0 := by
  intro u hu
  unfold seqQ2
  rw [seqI2_eq_zero u hu]
  simp

theorem seqQ2_nonneg : ∀ u, 0 ≤ seqQ2 u := by
  intro u
  by_cases hu : u ≤ 44
  · have h : ∀ u ∈ List.range 45, 0 ≤ seqI2 u := by decide +kernel
    have hu' := h u (by simp only [List.mem_range]; omega)
    unfold seqQ2
    exact div_nonneg (by exact_mod_cast hu') D2_pos.le
  · rw [seqQ2_eq_zero u (by omega)]

theorem seqQ2_sum : ((List.range 44).map fun (i : ℕ) => seqQ2 (i + 1)).sum = 1 := by
  have h1 : (List.range 44).map (fun (i : ℕ) => seqQ2 (i + 1))
      = ((List.range 44).map (fun (i : ℕ) => seqI2 (i + 1))).map
        (fun (z : ℤ) => (z : ℚ) / (D2 : ℚ)) := by
    rw [List.map_map]
    rfl
  have h2 : ((List.range 44).map fun (i : ℕ) => seqI2 (i + 1)).sum = (D2 : ℤ) := by
    decide +kernel
  rw [h1, map_cast_div_sum, h2, Int.cast_natCast]
  exact div_self D2_pos.ne'

lemma seqQ2_extra : seqQ2 1 = 0 := by
  have h : seqI2 1 = 0 := by decide +kernel
  unfold seqQ2
  rw [h]
  simp

theorem seqQ2_decay : ∀ u ≥ 1, tail44 seqQ2 u ≤ (4 / 3 : ℚ) * (u + 1) / 2 ^ u := by
  intro u hu1
  by_cases hu : u ≤ 44
  · have h : ∀ u ∈ List.range 45,
        (3 : ℤ) * 2 ^ u * tailI seqI2 u ≤ 4 * ((u : ℤ) + 1) * (D2 : ℤ) := by decide +kernel
    have hu' := h u (by simp only [List.mem_range]; omega)
    have hcast : (3 : ℚ) * 2 ^ u * (tailI seqI2 u : ℚ)
        ≤ 4 * ((u : ℚ) + 1) * (D2 : ℚ) := by exact_mod_cast hu'
    have h2 : (0 : ℚ) < 2 ^ u := by positivity
    rw [tail44_div hQ2, div_le_div_iff₀ D2_pos h2]
    linarith
  · rw [tail44_eq_zero_of_ge (by omega : 45 ≤ u)]
    positivity

theorem seqQ2_mono : ∀ u ≥ 2, seqQ2 (u + 1) ≤ seqQ2 u := by
  intro u hu1
  by_cases hu : u ≤ 44
  · have h : ∀ u ∈ List.range 45, 2 ≤ u → seqI2 (u + 1) ≤ seqI2 u := by decide +kernel
    have hu' := h u (by simp only [List.mem_range]; omega) hu1
    have hcast : (seqI2 (u + 1) : ℚ) ≤ (seqI2 u : ℚ) := by exact_mod_cast hu'
    unfold seqQ2
    first
      | exact div_le_div_of_nonneg_right hcast D2_pos.le
      | gcongr
  · rw [seqQ2_eq_zero (u + 1) (by omega), seqQ2_eq_zero u (by omega)]

theorem seqQ2_deltaK : ∀ k ≤ 20, ∀ u ≥ thr2 k, 0 ≤ deltaK seqQ2 k u := by
  intro k hk u hu
  by_cases hu44 : u ≤ 44
  · have h : ∀ k ∈ List.range 21, ∀ u ∈ List.range 45,
        thr2 k ≤ u → 0 ≤ deltaKI seqI2 k u := by decide +kernel
    have hu' := h k (by simp only [List.mem_range]; omega) u
      (by simp only [List.mem_range]; omega) hu
    rw [deltaK_div hQ2]
    exact div_nonneg (by exact_mod_cast hu') D2_pos.le
  · rw [deltaK_eq_zero_of_gt seqQ2_eq_zero (by omega)]

theorem wI2_pos : 0 < wI seqI2 := by decide +kernel

theorem seqQ2_bias : evenSum seqQ2 / wSum seqQ2 ≤ (12 / 100 : ℚ) := by
  have hb : ((100 : ℕ) : ℤ) * evenI seqI2 ≤ ((12 : ℕ) : ℤ) * wI seqI2 := by decide +kernel
  rw [evenSum_div hQ2, wSum_div hQ2]
  have := bias_le_of_int D2_pos wI2_pos (by norm_num) hb
  have e : ((12 : ℕ) : ℚ) / ((100 : ℕ) : ℚ) = 12 / 100 := by norm_num
  rw [e] at this
  exact this

/-- Sharp bias bound: the exact bias is `5529127706790241926476683493/47249243111653606602337836011 = 0.117020450...`. -/
theorem seqQ2_bias_sharp : evenSum seqQ2 / wSum seqQ2 ≤ (118 / 1000 : ℚ) := by
  have hb : ((1000 : ℕ) : ℤ) * evenI seqI2 ≤ ((118 : ℕ) : ℤ) * wI seqI2 := by decide +kernel
  rw [evenSum_div hQ2, wSum_div hQ2]
  have := bias_le_of_int D2_pos wI2_pos (by norm_num) hb
  have e : ((118 : ℕ) : ℚ) / ((1000 : ℕ) : ℚ) = 118 / 1000 := by norm_num
  rw [e] at this
  exact this

/-- Regime L=2 certificate: an explicit `p` with nonnegativity, support in `1..44`,
total mass `1`, `p 1 = 0`, decay, monotonicity, `Delta^k ≥ 0` (`k ≤ 20`) at the
thresholds, and bias `≤ 12/100`. -/
theorem exists_seqQ2 : ∃ p : ℕ → ℚ,
    (∀ u, 0 ≤ p u) ∧
    (∀ u, 44 < u → p u = 0) ∧
    ((List.range 44).map fun (i : ℕ) => p (i + 1)).sum = 1 ∧
    p 1 = 0 ∧
    (∀ u ≥ 1, tail44 p u ≤ (4 / 3 : ℚ) * (u + 1) / 2 ^ u) ∧
    (∀ u ≥ 2, p (u + 1) ≤ p u) ∧
    (∀ k ≤ 20, ∀ u ≥ thr2 k, 0 ≤ deltaK p k u) ∧
    evenSum p / wSum p ≤ 12 / 100 :=
  ⟨seqQ2, seqQ2_nonneg, seqQ2_eq_zero, seqQ2_sum, seqQ2_extra, seqQ2_decay,
    seqQ2_mono, seqQ2_deltaK, seqQ2_bias⟩


end CollatzConjecture.LpVertexBias
