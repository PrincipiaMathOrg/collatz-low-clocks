import Mathlib.Tactic.Ring

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-!
Sixteen original owner-1156 lap exclusions on the hard rare slice
(part `lean-bcdfee3d84f6`, triage classification `n-0b16f3c3b0`,
building on `n-e808e066f2`, ryansandford).

For the owner ray `owner z = 1524834053938 + 2^29 * 3^8 * z`
(`z = 23184 + 2^20 * t`), each of the sixteen rows of `n-e808e066f2`
gives, uniformly in `s` (with `w = s + 1 ≥ 1`):

* buyer clocks `cb` and helper clocks `ch` (positive-cycle rows:
  `cb = 31 + d`, `ch = 29 + d`, `t = a + 2^k w`,
  `t' = a + 3 * 2^(k-2) w`; negative-cycle rows: `cb = 29 + d`,
  `ch = 29 + d + p`, `t = a + 3^o * 2^k w`, `t' = a + 2^(k+p) w`)
  at which both buyer arms meet the corresponding helper arms,
  with endpoints `u + 3^(24+g+o) w` (lower) and
  `v + 3^(19+h+o) w` (upper) for the row's signed labels
  `(u, g)`, `(v, h)`, written here at `w = s + 1`;
* the helper parameter is strictly smaller, hence its exact
  original stock `2^65 * owner` is strictly smaller.

Proof shape: dyadic transport (the owner slope in `s` is exactly
`2^cb` times a power of `3`, so each parity word is constant in
`s`) plus exact base replay at `s = 0` by kernel decision.

Explicit remaining inputs, not proved here: `Lower16ThirdCost.owner_exact`
identifying `2^65 * owner z` as the exact original cost at actual
buyers (Foot/Guard geometry), construction of original
`Row314CommonRank.Paid` from these contacts, the selected
node-1156 residual/`¬ Paid` transport, the rare-slice congruence
`t ≡ 6021004 (mod 3^17)` phase selection, and the resulting
original Source exclusion.  Those enter only through the explicit
hypotheses of `q_of_contacts` / `not_source_of_paid`.  This
arithmetic core alone pays no buyer and discharges neither callback.
-/

namespace Owner1156LapExclusions16

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount n (T x)

theorem iter_succ' (k x : Nat) : iter (k + 1) x = T (iter k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (T x)

theorem oddCount_succ' (k x : Nat) :
    oddCount (k + 1) x
      = oddCount k x + (if iter k x % 2 = 1 then 1 else 0) := by
  induction k generalizing x with
  | zero =>
      by_cases h : x % 2 = 1 <;> simp [oddCount, iter, h]
  | succ k ih =>
      have h := ih (T x)
      show (if x % 2 = 1 then 1 else 0) + oddCount (k + 1) (T x)
          = ((if x % 2 = 1 then 1 else 0) + oddCount k (T x))
            + (if iter k (T x) % 2 = 1 then 1 else 0)
      rw [h]
      omega

theorem T_add_even (y t : Nat) :
    T (y + 2 * t) = T y + (if y % 2 = 1 then 3 * t else t) := by
  unfold T
  by_cases hy : y % 2 = 0
  · have h1 : (y + 2 * t) % 2 = 0 := by omega
    have h2 : ¬ y % 2 = 1 := by omega
    simp [h1, hy]
    omega
  · have h1 : ¬ (y + 2 * t) % 2 = 0 := by omega
    have h2 : y % 2 = 1 := by omega
    simp [h2]
    omega

/-- Exact dyadic transport of a high part through `k ≤ N` steps. -/
theorem transport (k N a u : Nat) (hk : k ≤ N) :
    iter k (a + 2 ^ N * u)
      = iter k a + 3 ^ oddCount k a * 2 ^ (N - k) * u := by
  induction k with
  | zero =>
      simp [iter, oddCount]
  | succ k ih =>
      have hkN : k < N := hk
      have ih' := ih (by omega)
      rw [iter_succ', iter_succ', ih', oddCount_succ']
      have hterm : 3 ^ oddCount k a * 2 ^ (N - k) * u
          = 2 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
        have hpow : 2 ^ (N - k) = 2 * 2 ^ (N - (k + 1)) := by
          have e : N - k = (N - (k + 1)) + 1 := by omega
          rw [e]
          exact (Nat.pow_succ 2 (N - (k + 1))).trans (Nat.mul_comm _ _)
        rw [hpow]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [hterm, T_add_even]
      by_cases hy : iter k a % 2 = 1
      · have h3 : 3 ^ (oddCount k a + 1) * 2 ^ (N - (k + 1)) * u
            = 3 * (3 ^ oddCount k a * 2 ^ (N - (k + 1)) * u) := by
          rw [Nat.pow_succ]
          simp [Nat.mul_left_comm, Nat.mul_comm]
        simp [hy, h3]
      · have hy0 : ¬ iter k a % 2 = 1 := hy
        simp [hy0]

/-- The owner-1156 ray. -/
def owner (z : Nat) : Nat := 1524834053938 + 3522410053632 * z

theorem owner_pos (z : Nat) : 0 < owner z := by
  unfold owner
  omega

theorem owner_strict_mono {z z' : Nat} (h : z' < z) :
    owner z' < owner z := by
  unfold owner
  omega

theorem stock_strict {z z' : Nat} (h : z' < z) :
    2 ^ 65 * owner z' < 2 ^ 65 * owner z :=
  Nat.mul_lt_mul_of_pos_left (owner_strict_mono h) (by decide)

/-- Affine owner form along a row: slope in `s` is `2^cb * c`. -/
theorem owner_affine {Z0 Sz cb c : Nat}
    (h : 3522410053632 * Sz = 2 ^ cb * c) (s : Nat) :
    owner (Z0 + Sz * s) = owner Z0 + 2 ^ cb * (c * s) := by
  have h1 : owner (Z0 + Sz * s)
      = owner Z0 + 3522410053632 * (Sz * s) := by
    unfold owner
    ring
  rw [h1]
  congr 1
  calc 3522410053632 * (Sz * s)
      = (3522410053632 * Sz) * s := by ring
    _ = 2 ^ cb * (c * s) := by rw [h]; ring

/-- Affine upper-arm form along a row. -/
theorem nine_owner_affine {Z0 Sz cb c : Nat}
    (h : 3522410053632 * Sz = 2 ^ cb * c) (s : Nat) :
    9 * owner (Z0 + Sz * s) - 1
      = (9 * owner Z0 - 1) + 2 ^ cb * ((9 * c) * s) := by
  rw [owner_affine h s]
  have h1 : 1 ≤ owner Z0 := owner_pos _
  have h2 : 2 ^ cb * ((9 * c) * s) = 9 * (2 ^ cb * (c * s)) := by ring
  rw [h2]
  generalize 2 ^ cb * (c * s) = X
  omega

/-- One arm contact from its base replay, odd count and slope identity. -/
theorem contact_of {cb a c E0 obl expl : Nat}
    (hbase : iter cb a = E0) (hodd : oddCount cb a = obl)
    (hslope : 3 ^ obl * c = 3 ^ expl) (s : Nat) :
    iter cb (a + 2 ^ cb * (c * s)) = E0 + 3 ^ expl * s := by
  rw [transport cb cb a (c * s) (Nat.le_refl cb), hbase, hodd]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  rw [← hslope]
  ring

/-- Row 0: a=14, k=181, d=199, p=2, o=1, labels (1,83)/(2,92);
    positive cycle, w = s + 1 ≥ 1. -/
def zB0 (s : Nat) : Nat := 3213876088517980551083924184682325205044405987565585685306000 + 2 ^ 201 * s
def zH0 (s : Nat) : Nat := 2410407066388485413312943138511743903783304490674189267655312 + 3 * 2 ^ 199 * s

theorem row0 (s : Nat) :
    iter 230 (owner (zB0 s)) = 3381391913522726342930221472392241170198527451848562 + 3 ^ 108 * s
      ∧ iter 228 (owner (zH0 s)) = 3381391913522726342930221472392241170198527451848562 + 3 ^ 108 * s
      ∧ iter 230 (9 * owner (zB0 s) - 1) = 273892744995340833777347939263771534786080723599733443 + 3 ^ 112 * s
      ∧ iter 228 (9 * owner (zH0 s) - 1) = 273892744995340833777347939263771534786080723599733443 + 3 ^ 112 * s
      ∧ zH0 s < zB0 s
      ∧ 2 ^ 65 * owner (zH0 s) < 2 ^ 65 * owner (zB0 s) := by
  have hlt : zH0 s < zB0 s := by
    have heq : zB0 s = zH0 s + 2 ^ 199 * (s + 1) := by
      unfold zB0 zH0; ring
    rw [heq]
    have : 0 < 2 ^ 199 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB0
    rw [owner_affine (Z0 := 3213876088517980551083924184682325205044405987565585685306000) (Sz := 2 ^ 201) (cb := 230) (c := 6561) (by decide) s]
    exact contact_of (obl := 100) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH0
    rw [owner_affine (Z0 := 2410407066388485413312943138511743903783304490674189267655312) (Sz := 3 * 2 ^ 199) (cb := 228) (c := 19683) (by decide) s]
    exact contact_of (obl := 99) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB0
    rw [nine_owner_affine (Z0 := 3213876088517980551083924184682325205044405987565585685306000) (Sz := 2 ^ 201) (cb := 230) (c := 6561) (by decide) s]
    exact contact_of (obl := 102) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH0
    rw [nine_owner_affine (Z0 := 2410407066388485413312943138511743903783304490674189267655312) (Sz := 3 * 2 ^ 199) (cb := 228) (c := 19683) (by decide) s]
    exact contact_of (obl := 101) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 1: a=-3809, k=183, d=203, p=1, o=1, labels (-1,91)/(-1,89);
    negative cycle, w = s + 1 ≥ 1. -/
def zB1 (s : Nat) : Nat := 38566513062215766613007090216187902460532871850787024053230224 + 3 * 2 ^ 203 * s
def zH1 (s : Nat) : Nat := 25711008708143844408671393477458601640355247900524681370819216 + 2 ^ 204 * s

theorem row1 (s : Nat) :
    iter 232 (owner (zB1 s)) = 22185312344622607535965183080365494317672538611578408720 + 3 ^ 116 * s
      ∧ iter 233 (owner (zH1 s)) = 22185312344622607535965183080365494317672538611578408720 + 3 ^ 116 * s
      ∧ iter 232 (9 * owner (zB1 s) - 1) = 10144175740568179028790664417176723510595582355545682 + 3 ^ 109 * s
      ∧ iter 233 (9 * owner (zH1 s) - 1) = 10144175740568179028790664417176723510595582355545682 + 3 ^ 109 * s
      ∧ zH1 s < zB1 s
      ∧ 2 ^ 65 * owner (zH1 s) < 2 ^ 65 * owner (zB1 s) := by
  have hlt : zH1 s < zB1 s := by
    have heq : zB1 s = zH1 s + 2 ^ 203 * (s + 1) := by
      unfold zB1 zH1; ring
    rw [heq]
    have : 0 < 2 ^ 203 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB1
    rw [owner_affine (Z0 := 38566513062215766613007090216187902460532871850787024053230224) (Sz := 3 * 2 ^ 203) (cb := 232) (c := 19683) (by decide) s]
    exact contact_of (obl := 107) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH1
    rw [owner_affine (Z0 := 25711008708143844408671393477458601640355247900524681370819216) (Sz := 2 ^ 204) (cb := 233) (c := 6561) (by decide) s]
    exact contact_of (obl := 108) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB1
    rw [nine_owner_affine (Z0 := 38566513062215766613007090216187902460532871850787024053230224) (Sz := 3 * 2 ^ 203) (cb := 232) (c := 19683) (by decide) s]
    exact contact_of (obl := 98) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH1
    rw [nine_owner_affine (Z0 := 25711008708143844408671393477458601640355247900524681370819216) (Sz := 2 ^ 204) (cb := 233) (c := 6561) (by decide) s]
    exact contact_of (obl := 99) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 2: a=3121, k=192, d=210, p=2, o=1, labels (2,89)/(2,92);
    positive cycle, w = s + 1 ≥ 1. -/
def zB2 (s : Nat) : Nat := 6582018229284824168619876730229402019930943462534319456667064976 + 2 ^ 212 * s
def zH2 (s : Nat) : Nat := 4936513671963618126464907547672051514948207596900739593318455952 + 3 * 2 ^ 210 * s

theorem row2 (s : Nat) :
    iter 241 (owner (zB2 s)) = 2465034704958067503996131453373943813074726512397600971 + 3 ^ 114 * s
      ∧ iter 239 (owner (zH2 s)) = 2465034704958067503996131453373943813074726512397600971 + 3 ^ 114 * s
      ∧ iter 241 (9 * owner (zB2 s) - 1) = 273892744995340833777347939263771534786080723599733443 + 3 ^ 112 * s
      ∧ iter 239 (9 * owner (zH2 s) - 1) = 273892744995340833777347939263771534786080723599733443 + 3 ^ 112 * s
      ∧ zH2 s < zB2 s
      ∧ 2 ^ 65 * owner (zH2 s) < 2 ^ 65 * owner (zB2 s) := by
  have hlt : zH2 s < zB2 s := by
    have heq : zB2 s = zH2 s + 2 ^ 210 * (s + 1) := by
      unfold zB2 zH2; ring
    rw [heq]
    have : 0 < 2 ^ 210 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB2
    rw [owner_affine (Z0 := 6582018229284824168619876730229402019930943462534319456667064976) (Sz := 2 ^ 212) (cb := 241) (c := 6561) (by decide) s]
    exact contact_of (obl := 106) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH2
    rw [owner_affine (Z0 := 4936513671963618126464907547672051514948207596900739593318455952) (Sz := 3 * 2 ^ 210) (cb := 239) (c := 19683) (by decide) s]
    exact contact_of (obl := 105) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB2
    rw [nine_owner_affine (Z0 := 6582018229284824168619876730229402019930943462534319456667064976) (Sz := 2 ^ 212) (cb := 241) (c := 6561) (by decide) s]
    exact contact_of (obl := 102) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH2
    rw [nine_owner_affine (Z0 := 4936513671963618126464907547672051514948207596900739593318455952) (Sz := 3 * 2 ^ 210) (cb := 239) (c := 19683) (by decide) s]
    exact contact_of (obl := 101) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 3: a=29555, k=192, d=210, p=2, o=1, labels (2,87)/(1,90);
    positive cycle, w = s + 1 ≥ 1. -/
def zB3 (s : Nat) : Nat := 6582018229284824168619876730229402019930943462534319484385122960 + 2 ^ 212 * s
def zH3 (s : Nat) : Nat := 4936513671963618126464907547672051514948207596900739621036513936 + 3 * 2 ^ 210 * s

theorem row3 (s : Nat) :
    iter 241 (owner (zB3 s)) = 273892744995340833777347939263771534786080723599733443 + 3 ^ 112 * s
      ∧ iter 239 (owner (zH3 s)) = 273892744995340833777347939263771534786080723599733443 + 3 ^ 112 * s
      ∧ iter 241 (9 * owner (zB3 s) - 1) = 30432527221704537086371993251530170531786747066637050 + 3 ^ 110 * s
      ∧ iter 239 (9 * owner (zH3 s) - 1) = 30432527221704537086371993251530170531786747066637050 + 3 ^ 110 * s
      ∧ zH3 s < zB3 s
      ∧ 2 ^ 65 * owner (zH3 s) < 2 ^ 65 * owner (zB3 s) := by
  have hlt : zH3 s < zB3 s := by
    have heq : zB3 s = zH3 s + 2 ^ 210 * (s + 1) := by
      unfold zB3 zH3; ring
    rw [heq]
    have : 0 < 2 ^ 210 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB3
    rw [owner_affine (Z0 := 6582018229284824168619876730229402019930943462534319484385122960) (Sz := 2 ^ 212) (cb := 241) (c := 6561) (by decide) s]
    exact contact_of (obl := 104) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH3
    rw [owner_affine (Z0 := 4936513671963618126464907547672051514948207596900739621036513936) (Sz := 3 * 2 ^ 210) (cb := 239) (c := 19683) (by decide) s]
    exact contact_of (obl := 103) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB3
    rw [nine_owner_affine (Z0 := 6582018229284824168619876730229402019930943462534319484385122960) (Sz := 2 ^ 212) (cb := 241) (c := 6561) (by decide) s]
    exact contact_of (obl := 100) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH3
    rw [nine_owner_affine (Z0 := 4936513671963618126464907547672051514948207596900739621036513936) (Sz := 3 * 2 ^ 210) (cb := 239) (c := 19683) (by decide) s]
    exact contact_of (obl := 99) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 4: a=5747, k=207, d=225, p=2, o=1, labels (2,98)/(2,99);
    positive cycle, w = s + 1 ≥ 1. -/
def zB4 (s : Nat) : Nat := 215679573337205118357336120696157045389097155380324579848834908183184 + 2 ^ 227 * s
def zH4 (s : Nat) : Nat := 161759680002903838768002090522117784041822866535243434886627687684752 + 3 * 2 ^ 225 * s

theorem row4 (s : Nat) :
    iter 256 (owner (zB4 s)) = 48519278097689642681155855396759336072749841943521979872829 + 3 ^ 123 * s
      ∧ iter 254 (owner (zH4 s)) = 48519278097689642681155855396759336072749841943521979872829 + 3 ^ 123 * s
      ∧ iter 256 (9 * owner (zB4 s) - 1) = 599003433304810403471059943169868346577158542512617035469 + 3 ^ 119 * s
      ∧ iter 254 (9 * owner (zH4 s) - 1) = 599003433304810403471059943169868346577158542512617035469 + 3 ^ 119 * s
      ∧ zH4 s < zB4 s
      ∧ 2 ^ 65 * owner (zH4 s) < 2 ^ 65 * owner (zB4 s) := by
  have hlt : zH4 s < zB4 s := by
    have heq : zB4 s = zH4 s + 2 ^ 225 * (s + 1) := by
      unfold zB4 zH4; ring
    rw [heq]
    have : 0 < 2 ^ 225 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB4
    rw [owner_affine (Z0 := 215679573337205118357336120696157045389097155380324579848834908183184) (Sz := 2 ^ 227) (cb := 256) (c := 6561) (by decide) s]
    exact contact_of (obl := 115) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH4
    rw [owner_affine (Z0 := 161759680002903838768002090522117784041822866535243434886627687684752) (Sz := 3 * 2 ^ 225) (cb := 254) (c := 19683) (by decide) s]
    exact contact_of (obl := 114) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB4
    rw [nine_owner_affine (Z0 := 215679573337205118357336120696157045389097155380324579848834908183184) (Sz := 2 ^ 227) (cb := 256) (c := 6561) (by decide) s]
    exact contact_of (obl := 109) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH4
    rw [nine_owner_affine (Z0 := 161759680002903838768002090522117784041822866535243434886627687684752) (Sz := 3 * 2 ^ 225) (cb := 254) (c := 19683) (by decide) s]
    exact contact_of (obl := 108) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 5: a=47343, k=207, d=225, p=2, o=1, labels (1,92)/(2,101);
    positive cycle, w = s + 1 ≥ 1. -/
def zB5 (s : Nat) : Nat := 215679573337205118357336120696157045389097155380324579848878524750480 + 2 ^ 227 * s
def zH5 (s : Nat) : Nat := 161759680002903838768002090522117784041822866535243434886671304252048 + 3 * 2 ^ 225 * s

theorem row5 (s : Nat) :
    iter 256 (owner (zB5 s)) = 66555937033867822607895549241096482953017615834735226164 + 3 ^ 117 * s
      ∧ iter 254 (owner (zH5 s)) = 66555937033867822607895549241096482953017615834735226164 + 3 ^ 117 * s
      ∧ iter 256 (9 * owner (zB5 s) - 1) = 5391030899743293631239539488528815119194426882613553319205 + 3 ^ 121 * s
      ∧ iter 254 (9 * owner (zH5 s) - 1) = 5391030899743293631239539488528815119194426882613553319205 + 3 ^ 121 * s
      ∧ zH5 s < zB5 s
      ∧ 2 ^ 65 * owner (zH5 s) < 2 ^ 65 * owner (zB5 s) := by
  have hlt : zH5 s < zB5 s := by
    have heq : zB5 s = zH5 s + 2 ^ 225 * (s + 1) := by
      unfold zB5 zH5; ring
    rw [heq]
    have : 0 < 2 ^ 225 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB5
    rw [owner_affine (Z0 := 215679573337205118357336120696157045389097155380324579848878524750480) (Sz := 2 ^ 227) (cb := 256) (c := 6561) (by decide) s]
    exact contact_of (obl := 109) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH5
    rw [owner_affine (Z0 := 161759680002903838768002090522117784041822866535243434886671304252048) (Sz := 3 * 2 ^ 225) (cb := 254) (c := 19683) (by decide) s]
    exact contact_of (obl := 108) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB5
    rw [nine_owner_affine (Z0 := 215679573337205118357336120696157045389097155380324579848878524750480) (Sz := 2 ^ 227) (cb := 256) (c := 6561) (by decide) s]
    exact contact_of (obl := 111) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH5
    rw [nine_owner_affine (Z0 := 161759680002903838768002090522117784041822866535243434886671304252048) (Sz := 3 * 2 ^ 225) (cb := 254) (c := 19683) (by decide) s]
    exact contact_of (obl := 110) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 6: a=51200, k=207, d=225, p=2, o=1, labels (2,94)/(2,101);
    positive cycle, w = s + 1 ≥ 1. -/
def zB6 (s : Nat) : Nat := 215679573337205118357336120696157045389097155380324579848882569108112 + 2 ^ 227 * s
def zH6 (s : Nat) : Nat := 161759680002903838768002090522117784041822866535243434886675348609680 + 3 * 2 ^ 225 * s

theorem row6 (s : Nat) :
    iter 256 (owner (zB6 s)) = 599003433304810403471059943169868346577158542512617035469 + 3 ^ 119 * s
      ∧ iter 254 (owner (zH6 s)) = 599003433304810403471059943169868346577158542512617035469 + 3 ^ 119 * s
      ∧ iter 256 (9 * owner (zB6 s) - 1) = 5391030899743293631239539488528815119194426882613553319205 + 3 ^ 121 * s
      ∧ iter 254 (9 * owner (zH6 s) - 1) = 5391030899743293631239539488528815119194426882613553319205 + 3 ^ 121 * s
      ∧ zH6 s < zB6 s
      ∧ 2 ^ 65 * owner (zH6 s) < 2 ^ 65 * owner (zB6 s) := by
  have hlt : zH6 s < zB6 s := by
    have heq : zB6 s = zH6 s + 2 ^ 225 * (s + 1) := by
      unfold zB6 zH6; ring
    rw [heq]
    have : 0 < 2 ^ 225 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB6
    rw [owner_affine (Z0 := 215679573337205118357336120696157045389097155380324579848882569108112) (Sz := 2 ^ 227) (cb := 256) (c := 6561) (by decide) s]
    exact contact_of (obl := 111) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH6
    rw [owner_affine (Z0 := 161759680002903838768002090522117784041822866535243434886675348609680) (Sz := 3 * 2 ^ 225) (cb := 254) (c := 19683) (by decide) s]
    exact contact_of (obl := 110) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB6
    rw [nine_owner_affine (Z0 := 215679573337205118357336120696157045389097155380324579848882569108112) (Sz := 2 ^ 227) (cb := 256) (c := 6561) (by decide) s]
    exact contact_of (obl := 111) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH6
    rw [nine_owner_affine (Z0 := 161759680002903838768002090522117784041822866535243434886675348609680) (Sz := 3 * 2 ^ 225) (cb := 254) (c := 19683) (by decide) s]
    exact contact_of (obl := 110) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 7: a=34093, k=208, d=226, p=2, o=1, labels (1,95)/(2,102);
    positive cycle, w = s + 1 ≥ 1. -/
def zB7 (s : Nat) : Nat := 431359146674410236714672241392314090778194310760649159697693513112208 + 2 ^ 228 * s
def zH7 (s : Nat) : Nat := 323519360005807677536004181044235568083645733070486869773279072115344 + 3 * 2 ^ 226 * s

theorem row7 (s : Nat) :
    iter 257 (owner (zB7 s)) = 1797010299914431210413179829509605039731475627537851106402 + 3 ^ 120 * s
      ∧ iter 255 (owner (zH7 s)) = 1797010299914431210413179829509605039731475627537851106402 + 3 ^ 120 * s
      ∧ iter 257 (9 * owner (zB7 s) - 1) = 16173092699229880893718618465586445357583280647840659957611 + 3 ^ 122 * s
      ∧ iter 255 (9 * owner (zH7 s) - 1) = 16173092699229880893718618465586445357583280647840659957611 + 3 ^ 122 * s
      ∧ zH7 s < zB7 s
      ∧ 2 ^ 65 * owner (zH7 s) < 2 ^ 65 * owner (zB7 s) := by
  have hlt : zH7 s < zB7 s := by
    have heq : zB7 s = zH7 s + 2 ^ 226 * (s + 1) := by
      unfold zB7 zH7; ring
    rw [heq]
    have : 0 < 2 ^ 226 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB7
    rw [owner_affine (Z0 := 431359146674410236714672241392314090778194310760649159697693513112208) (Sz := 2 ^ 228) (cb := 257) (c := 6561) (by decide) s]
    exact contact_of (obl := 112) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH7
    rw [owner_affine (Z0 := 323519360005807677536004181044235568083645733070486869773279072115344) (Sz := 3 * 2 ^ 226) (cb := 255) (c := 19683) (by decide) s]
    exact contact_of (obl := 111) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB7
    rw [nine_owner_affine (Z0 := 431359146674410236714672241392314090778194310760649159697693513112208) (Sz := 2 ^ 228) (cb := 257) (c := 6561) (by decide) s]
    exact contact_of (obl := 112) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH7
    rw [nine_owner_affine (Z0 := 323519360005807677536004181044235568083645733070486869773279072115344) (Sz := 3 * 2 ^ 226) (cb := 255) (c := 19683) (by decide) s]
    exact contact_of (obl := 111) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 8: a=34144, k=208, d=226, p=2, o=1, labels (2,95)/(2,102);
    positive cycle, w = s + 1 ≥ 1. -/
def zB8 (s : Nat) : Nat := 431359146674410236714672241392314090778194310760649159697693566589584 + 2 ^ 228 * s
def zH8 (s : Nat) : Nat := 323519360005807677536004181044235568083645733070486869773279125592720 + 3 * 2 ^ 226 * s

theorem row8 (s : Nat) :
    iter 257 (owner (zB8 s)) = 1797010299914431210413179829509605039731475627537851106403 + 3 ^ 120 * s
      ∧ iter 255 (owner (zH8 s)) = 1797010299914431210413179829509605039731475627537851106403 + 3 ^ 120 * s
      ∧ iter 257 (9 * owner (zB8 s) - 1) = 16173092699229880893718618465586445357583280647840659957611 + 3 ^ 122 * s
      ∧ iter 255 (9 * owner (zH8 s) - 1) = 16173092699229880893718618465586445357583280647840659957611 + 3 ^ 122 * s
      ∧ zH8 s < zB8 s
      ∧ 2 ^ 65 * owner (zH8 s) < 2 ^ 65 * owner (zB8 s) := by
  have hlt : zH8 s < zB8 s := by
    have heq : zB8 s = zH8 s + 2 ^ 226 * (s + 1) := by
      unfold zB8 zH8; ring
    rw [heq]
    have : 0 < 2 ^ 226 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB8
    rw [owner_affine (Z0 := 431359146674410236714672241392314090778194310760649159697693566589584) (Sz := 2 ^ 228) (cb := 257) (c := 6561) (by decide) s]
    exact contact_of (obl := 112) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH8
    rw [owner_affine (Z0 := 323519360005807677536004181044235568083645733070486869773279125592720) (Sz := 3 * 2 ^ 226) (cb := 255) (c := 19683) (by decide) s]
    exact contact_of (obl := 111) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB8
    rw [nine_owner_affine (Z0 := 431359146674410236714672241392314090778194310760649159697693566589584) (Sz := 2 ^ 228) (cb := 257) (c := 6561) (by decide) s]
    exact contact_of (obl := 112) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH8
    rw [nine_owner_affine (Z0 := 323519360005807677536004181044235568083645733070486869773279125592720) (Sz := 3 * 2 ^ 226) (cb := 255) (c := 19683) (by decide) s]
    exact contact_of (obl := 111) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 9: a=-1955, k=209, d=229, p=1, o=1, labels (-1,108)/(-1,106);
    negative cycle, w = s + 1 ≥ 1. -/
def zB9 (s : Nat) : Nat := 2588154880046461420288033448353884544669165864563894958185944533981840 + 3 * 2 ^ 229 * s
def zH9 (s : Nat) : Nat := 1725436586697640946858688965569256363112777243042596638790629006006928 + 2 ^ 230 * s

theorem row9 (s : Nat) :
    iter 258 (owner (zB9 s)) = 2865014852390475710679572105323242035759805416923029389510561522 + 3 ^ 133 * s
      ∧ iter 259 (owner (zH9 s)) = 2865014852390475710679572105323242035759805416923029389510561522 + 3 ^ 133 * s
      ∧ iter 258 (9 * owner (zB9 s) - 1) = 1310020508637620352391208095712502073964245732475093456566328 + 3 ^ 126 * s
      ∧ iter 259 (9 * owner (zH9 s) - 1) = 1310020508637620352391208095712502073964245732475093456566328 + 3 ^ 126 * s
      ∧ zH9 s < zB9 s
      ∧ 2 ^ 65 * owner (zH9 s) < 2 ^ 65 * owner (zB9 s) := by
  have hlt : zH9 s < zB9 s := by
    have heq : zB9 s = zH9 s + 2 ^ 229 * (s + 1) := by
      unfold zB9 zH9; ring
    rw [heq]
    have : 0 < 2 ^ 229 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB9
    rw [owner_affine (Z0 := 2588154880046461420288033448353884544669165864563894958185944533981840) (Sz := 3 * 2 ^ 229) (cb := 258) (c := 19683) (by decide) s]
    exact contact_of (obl := 124) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH9
    rw [owner_affine (Z0 := 1725436586697640946858688965569256363112777243042596638790629006006928) (Sz := 2 ^ 230) (cb := 259) (c := 6561) (by decide) s]
    exact contact_of (obl := 125) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB9
    rw [nine_owner_affine (Z0 := 2588154880046461420288033448353884544669165864563894958185944533981840) (Sz := 3 * 2 ^ 229) (cb := 258) (c := 19683) (by decide) s]
    exact contact_of (obl := 115) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH9
    rw [nine_owner_affine (Z0 := 1725436586697640946858688965569256363112777243042596638790629006006928) (Sz := 2 ^ 230) (cb := 259) (c := 6561) (by decide) s]
    exact contact_of (obl := 116) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 10: a=-50252, k=212, d=232, p=3, o=2, labels (-10,102)/(-7,107);
    negative cycle, w = s + 1 ≥ 1. -/
def zB10 (s : Nat) : Nat := 62115717121115074086912802760493229072059980749533478996462665321175696 + 9 * 2 ^ 232 * s
def zH10 (s : Nat) : Nat := 55213970774324510299478046898216203619608871777363092441300141097376400 + 2 ^ 235 * s

theorem row10 (s : Nat) :
    iter 261 (owner (zB10 s)) = 11790184577738583171520872861412518665678211592275841109096951 + 3 ^ 128 * s
      ∧ iter 264 (owner (zH10 s)) = 11790184577738583171520872861412518665678211592275841109096951 + 3 ^ 128 * s
      ∧ iter 261 (9 * owner (zB10 s) - 1) = 11790184577738583171520872861412518665678211592275841109096954 + 3 ^ 128 * s
      ∧ iter 264 (9 * owner (zH10 s) - 1) = 11790184577738583171520872861412518665678211592275841109096954 + 3 ^ 128 * s
      ∧ zH10 s < zB10 s
      ∧ 2 ^ 65 * owner (zH10 s) < 2 ^ 65 * owner (zB10 s) := by
  have hlt : zH10 s < zB10 s := by
    have heq : zB10 s = zH10 s + 2 ^ 232 * (s + 1) := by
      unfold zB10 zH10; ring
    rw [heq]
    have : 0 < 2 ^ 232 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB10
    rw [owner_affine (Z0 := 62115717121115074086912802760493229072059980749533478996462665321175696) (Sz := 9 * 2 ^ 232) (cb := 261) (c := 59049) (by decide) s]
    exact contact_of (obl := 118) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH10
    rw [owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300141097376400) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 120) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB10
    rw [nine_owner_affine (Z0 := 62115717121115074086912802760493229072059980749533478996462665321175696) (Sz := 9 * 2 ^ 232) (cb := 261) (c := 59049) (by decide) s]
    exact contact_of (obl := 116) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH10
    rw [nine_owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300141097376400) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 118) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 11: a=496, k=213, d=231, p=2, o=1, labels (1,102)/(2,109);
    positive cycle, w = s + 1 ≥ 1. -/
def zB11 (s : Nat) : Nat := 13803492693581127574869511724554050904902217944340773110325048967715472 + 2 ^ 233 * s
def zH11 (s : Nat) : Nat := 10352619520185845681152133793415538178676663458255579832743786855815824 + 3 * 2 ^ 231 * s

theorem row11 (s : Nat) :
    iter 262 (owner (zB11 s)) = 3930061525912861057173624287137506221892737197425280369698988 + 3 ^ 127 * s
      ∧ iter 260 (owner (zH11 s)) = 3930061525912861057173624287137506221892737197425280369698988 + 3 ^ 127 * s
      ∧ iter 262 (9 * owner (zB11 s) - 1) = 35370553733215749514562618584237555997034634776827523327290885 + 3 ^ 129 * s
      ∧ iter 260 (9 * owner (zH11 s) - 1) = 35370553733215749514562618584237555997034634776827523327290885 + 3 ^ 129 * s
      ∧ zH11 s < zB11 s
      ∧ 2 ^ 65 * owner (zH11 s) < 2 ^ 65 * owner (zB11 s) := by
  have hlt : zH11 s < zB11 s := by
    have heq : zB11 s = zH11 s + 2 ^ 231 * (s + 1) := by
      unfold zB11 zH11; ring
    rw [heq]
    have : 0 < 2 ^ 231 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB11
    rw [owner_affine (Z0 := 13803492693581127574869511724554050904902217944340773110325048967715472) (Sz := 2 ^ 233) (cb := 262) (c := 6561) (by decide) s]
    exact contact_of (obl := 119) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH11
    rw [owner_affine (Z0 := 10352619520185845681152133793415538178676663458255579832743786855815824) (Sz := 3 * 2 ^ 231) (cb := 260) (c := 19683) (by decide) s]
    exact contact_of (obl := 118) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB11
    rw [nine_owner_affine (Z0 := 13803492693581127574869511724554050904902217944340773110325048967715472) (Sz := 2 ^ 233) (cb := 262) (c := 6561) (by decide) s]
    exact contact_of (obl := 119) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH11
    rw [nine_owner_affine (Z0 := 10352619520185845681152133793415538178676663458255579832743786855815824) (Sz := 3 * 2 ^ 231) (cb := 260) (c := 19683) (by decide) s]
    exact contact_of (obl := 118) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 12: a=9023, k=214, d=232, p=2, o=1, labels (1,101)/(2,107);
    positive cycle, w = s + 1 ≥ 1. -/
def zB12 (s : Nat) : Nat := 27606985387162255149739023449108101809804435888681546220650106356521616 + 2 ^ 234 * s
def zH12 (s : Nat) : Nat := 20705239040371691362304267586831076357353326916511159665487582132722320 + 3 * 2 ^ 232 * s

theorem row12 (s : Nat) :
    iter 263 (owner (zB12 s)) = 1310020508637620352391208095712502073964245732475093456566330 + 3 ^ 126 * s
      ∧ iter 261 (owner (zH12 s)) = 1310020508637620352391208095712502073964245732475093456566330 + 3 ^ 126 * s
      ∧ iter 263 (9 * owner (zB12 s) - 1) = 3930061525912861057173624287137506221892737197425280369698989 + 3 ^ 127 * s
      ∧ iter 261 (9 * owner (zH12 s) - 1) = 3930061525912861057173624287137506221892737197425280369698989 + 3 ^ 127 * s
      ∧ zH12 s < zB12 s
      ∧ 2 ^ 65 * owner (zH12 s) < 2 ^ 65 * owner (zB12 s) := by
  have hlt : zH12 s < zB12 s := by
    have heq : zB12 s = zH12 s + 2 ^ 232 * (s + 1) := by
      unfold zB12 zH12; ring
    rw [heq]
    have : 0 < 2 ^ 232 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB12
    rw [owner_affine (Z0 := 27606985387162255149739023449108101809804435888681546220650106356521616) (Sz := 2 ^ 234) (cb := 263) (c := 6561) (by decide) s]
    exact contact_of (obl := 118) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH12
    rw [owner_affine (Z0 := 20705239040371691362304267586831076357353326916511159665487582132722320) (Sz := 3 * 2 ^ 232) (cb := 261) (c := 19683) (by decide) s]
    exact contact_of (obl := 117) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB12
    rw [nine_owner_affine (Z0 := 27606985387162255149739023449108101809804435888681546220650106356521616) (Sz := 2 ^ 234) (cb := 263) (c := 6561) (by decide) s]
    exact contact_of (obl := 117) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH12
    rw [nine_owner_affine (Z0 := 20705239040371691362304267586831076357353326916511159665487582132722320) (Sz := 3 * 2 ^ 232) (cb := 261) (c := 19683) (by decide) s]
    exact contact_of (obl := 116) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 13: a=1808, k=215, d=233, p=2, o=1, labels (2,104)/(2,103);
    positive cycle, w = s + 1 ≥ 1. -/
def zB13 (s : Nat) : Nat := 55213970774324510299478046898216203619608871777363092441300195686242960 + 2 ^ 235 * s
def zH13 (s : Nat) : Nat := 41410478080743382724608535173662152714706653833022319330975147238644368 + 3 * 2 ^ 233 * s

theorem row13 (s : Nat) :
    iter 264 (owner (zB13 s)) = 35370553733215749514562618584237555997034634776827523327290885 + 3 ^ 129 * s
      ∧ iter 262 (owner (zH13 s)) = 35370553733215749514562618584237555997034634776827523327290885 + 3 ^ 129 * s
      ∧ iter 264 (9 * owner (zB13 s) - 1) = 48519278097689642681155855396759336072749841943521979872829 + 3 ^ 123 * s
      ∧ iter 262 (9 * owner (zH13 s) - 1) = 48519278097689642681155855396759336072749841943521979872829 + 3 ^ 123 * s
      ∧ zH13 s < zB13 s
      ∧ 2 ^ 65 * owner (zH13 s) < 2 ^ 65 * owner (zB13 s) := by
  have hlt : zH13 s < zB13 s := by
    have heq : zB13 s = zH13 s + 2 ^ 233 * (s + 1) := by
      unfold zB13 zH13; ring
    rw [heq]
    have : 0 < 2 ^ 233 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB13
    rw [owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300195686242960) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 121) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH13
    rw [owner_affine (Z0 := 41410478080743382724608535173662152714706653833022319330975147238644368) (Sz := 3 * 2 ^ 233) (cb := 262) (c := 19683) (by decide) s]
    exact contact_of (obl := 120) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB13
    rw [nine_owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300195686242960) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 113) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH13
    rw [nine_owner_affine (Z0 := 41410478080743382724608535173662152714706653833022319330975147238644368) (Sz := 3 * 2 ^ 233) (cb := 262) (c := 19683) (by decide) s]
    exact contact_of (obl := 112) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 14: a=1911, k=215, d=233, p=2, o=1, labels (2,104)/(2,104);
    positive cycle, w = s + 1 ≥ 1. -/
def zB14 (s : Nat) : Nat := 55213970774324510299478046898216203619608871777363092441300195794246288 + 2 ^ 235 * s
def zH14 (s : Nat) : Nat := 41410478080743382724608535173662152714706653833022319330975147346647696 + 3 * 2 ^ 233 * s

theorem row14 (s : Nat) :
    iter 264 (owner (zB14 s)) = 35370553733215749514562618584237555997034634776827523327290885 + 3 ^ 129 * s
      ∧ iter 262 (owner (zH14 s)) = 35370553733215749514562618584237555997034634776827523327290885 + 3 ^ 129 * s
      ∧ iter 264 (9 * owner (zB14 s) - 1) = 145557834293068928043467566190278008218249525830565939618483 + 3 ^ 124 * s
      ∧ iter 262 (9 * owner (zH14 s) - 1) = 145557834293068928043467566190278008218249525830565939618483 + 3 ^ 124 * s
      ∧ zH14 s < zB14 s
      ∧ 2 ^ 65 * owner (zH14 s) < 2 ^ 65 * owner (zB14 s) := by
  have hlt : zH14 s < zB14 s := by
    have heq : zB14 s = zH14 s + 2 ^ 233 * (s + 1) := by
      unfold zB14 zH14; ring
    rw [heq]
    have : 0 < 2 ^ 233 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB14
    rw [owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300195794246288) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 121) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH14
    rw [owner_affine (Z0 := 41410478080743382724608535173662152714706653833022319330975147346647696) (Sz := 3 * 2 ^ 233) (cb := 262) (c := 19683) (by decide) s]
    exact contact_of (obl := 120) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB14
    rw [nine_owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300195794246288) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 114) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH14
    rw [nine_owner_affine (Z0 := 41410478080743382724608535173662152714706653833022319330975147346647696) (Sz := 3 * 2 ^ 233) (cb := 262) (c := 19683) (by decide) s]
    exact contact_of (obl := 113) (by decide +kernel) (by decide +kernel) (by decide) s

/-- Row 15: a=16587, k=215, d=233, p=2, o=1, labels (2,97)/(2,107);
    positive cycle, w = s + 1 ≥ 1. -/
def zB15 (s : Nat) : Nat := 55213970774324510299478046898216203619608871777363092441300211183147664 + 2 ^ 235 * s
def zH15 (s : Nat) : Nat := 41410478080743382724608535173662152714706653833022319330975162735549072 + 3 * 2 ^ 233 * s

theorem row15 (s : Nat) :
    iter 264 (owner (zB15 s)) = 16173092699229880893718618465586445357583280647840659957611 + 3 ^ 122 * s
      ∧ iter 262 (owner (zH15 s)) = 16173092699229880893718618465586445357583280647840659957611 + 3 ^ 122 * s
      ∧ iter 264 (9 * owner (zB15 s) - 1) = 3930061525912861057173624287137506221892737197425280369698989 + 3 ^ 127 * s
      ∧ iter 262 (9 * owner (zH15 s) - 1) = 3930061525912861057173624287137506221892737197425280369698989 + 3 ^ 127 * s
      ∧ zH15 s < zB15 s
      ∧ 2 ^ 65 * owner (zH15 s) < 2 ^ 65 * owner (zB15 s) := by
  have hlt : zH15 s < zB15 s := by
    have heq : zB15 s = zH15 s + 2 ^ 233 * (s + 1) := by
      unfold zB15 zH15; ring
    rw [heq]
    have : 0 < 2 ^ 233 * (s + 1) := Nat.mul_pos (by decide) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, hlt, stock_strict hlt⟩
  · unfold zB15
    rw [owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300211183147664) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 114) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH15
    rw [owner_affine (Z0 := 41410478080743382724608535173662152714706653833022319330975162735549072) (Sz := 3 * 2 ^ 233) (cb := 262) (c := 19683) (by decide) s]
    exact contact_of (obl := 113) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zB15
    rw [nine_owner_affine (Z0 := 55213970774324510299478046898216203619608871777363092441300211183147664) (Sz := 2 ^ 235) (cb := 264) (c := 6561) (by decide) s]
    exact contact_of (obl := 117) (by decide +kernel) (by decide +kernel) (by decide) s
  · unfold zH15
    rw [nine_owner_affine (Z0 := 41410478080743382724608535173662152714706653833022319330975162735549072) (Sz := 3 * 2 ^ 233) (cb := 262) (c := 19683) (by decide) s]
    exact contact_of (obl := 116) (by decide +kernel) (by decide +kernel) (by decide) s

/-- `Q`-equivalence consumer: under a `T`-invariant predicate, the
    two contacts identify `Q` at the buyer with `Q` at the helper. -/
theorem q_of_contacts {P : Nat → Prop}
    (hP : ∀ x, P (T x) ↔ P x)
    {a a' b b' : Nat} {m n : Nat}
    (hlow : iter m a = iter n a')
    (hup : iter m b = iter n b') :
    (P a ↔ P b) ↔ (P a' ↔ P b') := by
  have hiter : ∀ k x, P (iter k x) ↔ P x := by
    intro k
    induction k with
    | zero => intro x; exact Iff.rfl
    | succ k ih =>
        intro x
        show P (iter k (T x)) ↔ P x
        exact (ih (T x)).trans (hP x)
  have ha : P a ↔ P a' := (hiter m a).symm.trans (by rw [hlow]; exact hiter n a')
  have hb : P b ↔ P b' := (hiter m b).symm.trans (by rw [hup]; exact hiter n b')
  constructor
  · intro h
    exact ha.symm.trans (h.trans hb)
  · intro h
    exact ha.trans (h.trans hb.symm)

/-- Source-exclusion consumer interface: a proved original `Paid`
    at the owner contradicts the selected residual owner's
    `¬ Paid` field.  The `Paid` proof and the residual transport
    are explicit inputs, not proved here. -/
theorem not_source_of_paid {Paid Source : Prop}
    (hpaid : Paid) (hsrc : Source → ¬ Paid) : ¬ Source :=
  fun hs => hsrc hs hpaid

#print axioms row0
#print axioms row15
#print axioms q_of_contacts

end Owner1156LapExclusions16
