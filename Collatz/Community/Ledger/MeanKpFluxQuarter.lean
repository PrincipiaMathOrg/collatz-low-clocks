import Mathlib

/-! Mean-kp flux ratio and quarter-mode next-signed identities
(lean-26e31532c877, from thinking-c note n-f6543fb9d2).

Abstract finite-sum identities only.  Branch law: for a state with
exponent `e`, the two branches are `(a,b) = (0,0)` with probability
`Q` and `(1,1)` with probability `P` when `e` is even, and
`(a,b) = (1,0)` with probability `Q` and `(0,1)` with probability
`P` when `e` is odd.  Here the `Bool` index `false` is the
`Q`-branch and `true` is the `P`-branch.

The incoming-mean theorems are stated for an arbitrary finite index
set and an arbitrary filter predicate (survival and target layer),
so incoming sources are NOT restricted to any `k`/`kp` range: sources
with `k = -1`, `k = 3`, or `kp = 0` are included exactly as the
filter admits them.  The quarter-mode identity takes the per-branch
signed coefficient formula (n-e71b05f278 section 5 form, as recorded
in n-f6543fb9d2) as the definition of `signedCoeff`; the bridge
theorem states the identity for any per-state signed branch sum
equal to that coefficient, which is the explicit hypothesis form.
No nonnegativity of weights is needed for these identities, and no
meander limit, decay bound, or persistence statement is asserted. -/

namespace MeanKpFluxQuarter

open Finset

/-- The `a`-increment on branch `t` (`false` = `Q`-branch,
`true` = `P`-branch) for a state with exponent `e`. -/
def branchA (e : ℕ) (t : Bool) : ℚ :=
  if Even e then (if t then 1 else 0) else (if t then 0 else 1)

/-- The `b`-increment on branch `t`, the same for both parities. -/
def branchB (t : Bool) : ℚ :=
  if t then 1 else 0

/-- Branch probability: `Q` on `false`, `P` on `true`. -/
def branchPr (P Q : ℚ) (t : Bool) : ℚ :=
  if t then P else Q

/-- `E[b | state] = P` exactly, for either parity of `e`. -/
theorem expect_b (P Q : ℚ) :
    ∑ t : Bool, branchPr P Q t * branchB t = P := by
  simp [branchPr, branchB]

/-- `E[a | state] = 1/2 + (P - 1/2) * (-1)^e`, given `Q = 1 - P`. -/
theorem expect_a (P Q : ℚ) (hQ : Q = 1 - P) (e : ℕ) :
    ∑ t : Bool, branchPr P Q t * branchA e t
      = 1 / 2 + (P - 1 / 2) * (-1 : ℚ) ^ e := by
  by_cases he : Even e
  · rw [he.neg_one_pow]
    simp [branchPr, branchA, he]
  · have ho : Odd e := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow]
    simp [branchPr, branchA, he, hQ]
    ring

/-- Renormalisation cancellation: dividing every incoming mass by
the same nonzero total `tot` does not change the incoming mean. -/
theorem incoming_mean_renorm {ι : Type*} (s : Finset ι)
    (m kpn : ι → ℚ) (tot : ℚ) (htot : tot ≠ 0) :
    (∑ i ∈ s, m i * kpn i / tot) / (∑ i ∈ s, m i / tot)
      = (∑ i ∈ s, m i * kpn i) / (∑ i ∈ s, m i) := by
  rw [← Finset.sum_div, ← Finset.sum_div]
  field_simp

/-- The same cancellation for the surviving incoming records to a
fixed target layer `K`: the filter predicate `surv` and layer
function `kn` are arbitrary, and no source range is excluded. -/
theorem incoming_mean_renorm_filter {ι : Type*} (s : Finset ι)
    (surv : ι → Prop) [DecidablePred surv] (kn : ι → ℤ) (K : ℤ)
    (m kpn : ι → ℚ) (tot : ℚ) (htot : tot ≠ 0) :
    (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i * kpn i / tot)
        / (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i / tot)
      = (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i * kpn i)
        / (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i) :=
  incoming_mean_renorm _ m kpn tot htot

/-- Flux decomposition of the incoming `kp'` numerator from
`kpn = kp + b - inc` pointwise: pre-`kp` selection term, plus the
`b`-sum, minus `inc` times the incoming mass. -/
theorem incoming_kpn_flux {ι : Type*} (s : Finset ι)
    (m kp b kpn : ι → ℚ) (inc : ℚ)
    (h : ∀ i ∈ s, kpn i = kp i + b i - inc) :
    ∑ i ∈ s, m i * kpn i
      = (∑ i ∈ s, m i * kp i) + (∑ i ∈ s, m i * b i)
        - inc * ∑ i ∈ s, m i := by
  have h1 : ∑ i ∈ s, m i * kpn i
      = ∑ i ∈ s, (m i * kp i + m i * b i - inc * m i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i hi]
    ring
  rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]

/-- Combined incoming mean-kp flux identity: the next-layer mean
equals `(pre-kp sum + b sum - inc * mass) / mass`, with the total
renormalisation cancelled.  Stated for the filtered surviving
incoming set to layer `K`, over all admitted sources. -/
theorem incoming_mean_flux {ι : Type*} (s : Finset ι)
    (surv : ι → Prop) [DecidablePred surv] (kn : ι → ℤ) (K : ℤ)
    (m kp b kpn : ι → ℚ) (inc tot : ℚ) (htot : tot ≠ 0)
    (h : ∀ i ∈ s.filter (fun i => surv i ∧ kn i = K),
      kpn i = kp i + b i - inc) :
    (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i * kpn i / tot)
        / (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i / tot)
      = ((∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i * kp i)
          + (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i * b i)
          - inc * ∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i)
        / (∑ i ∈ s.filter (fun i => surv i ∧ kn i = K), m i) := by
  rw [incoming_mean_renorm_filter s surv kn K m kpn tot htot,
    incoming_kpn_flux _ m kp b kpn inc h]

/-- Quarter-mode component `A_j`: signed weight of even-`e` states
with `d = j`, sign `(-1)^(e/2)`. -/
def quarterA {ι : Type*} (s : Finset ι) (wt : ι → ℚ)
    (e d : ι → ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ s.filter (fun i => Even (e i) ∧ d i = j),
    wt i * (-1 : ℚ) ^ (e i / 2)

/-- Quarter-mode component `B_j`: signed weight of odd-`e` states
with `d = j`, sign `(-1)^((e+1)/2)`. -/
def quarterB {ι : Type*} (s : Finset ι) (wt : ι → ℚ)
    (e d : ι → ℕ) (j : ℕ) : ℚ :=
  ∑ i ∈ s.filter (fun i => Odd (e i) ∧ d i = j),
    wt i * (-1 : ℚ) ^ ((e i + 1) / 2)

/-- Per-state next-signed branch coefficient, in the
n-e71b05f278 section 5 form: even `e` contributes
`(-1)^(e/2) * (Q - P)` at `d = 0` and `(-1)^(e/2) * (Q + P)` at
`d = 1`; odd `e` contributes `-(-1)^((e+1)/2) * (P + Q)` at
`d = 0` and `-(-1)^((e+1)/2) * (P - Q)` at `d = 1`. -/
def signedCoeff (P Q : ℚ) (e d : ℕ) : ℚ :=
  if Even e then
    (-1 : ℚ) ^ (e / 2) * (if d = 0 then Q - P else Q + P)
  else
    -((-1 : ℚ) ^ ((e + 1) / 2)) * (if d = 0 then P + Q else P - Q)

/-- The parity class `d = ((kp - k) % 2).toNat` always lies in
`{0, 1}`, as required by the quarter-mode identity. -/
theorem d_toNat_mem (a : ℤ) : (a % 2).toNat = 0 ∨ (a % 2).toNat = 1 := by
  have h1 : 0 ≤ a % 2 := Int.emod_nonneg a (by norm_num)
  have h2 : a % 2 < 2 := Int.emod_lt a (by norm_num)
  omega

/-- Quarter-mode identity: the total next-signed numerator before
exclusions is `(Q-P) A_0 + (Q+P) A_1 - (P+Q) B_0 - (P-Q) B_1`. -/
theorem quarter_identity {ι : Type*} (s : Finset ι) (wt : ι → ℚ)
    (e d : ι → ℕ) (P Q : ℚ)
    (hd : ∀ i ∈ s, d i = 0 ∨ d i = 1) :
    ∑ i ∈ s, wt i * signedCoeff P Q (e i) (d i)
      = (Q - P) * quarterA s wt e d 0 + (Q + P) * quarterA s wt e d 1
        - (P + Q) * quarterB s wt e d 0
        - (P - Q) * quarterB s wt e d 1 := by
  have hpoint : ∀ i ∈ s, wt i * signedCoeff P Q (e i) (d i)
      = (Q - P) * (if Even (e i) ∧ d i = 0
            then wt i * (-1 : ℚ) ^ (e i / 2) else 0)
        + (Q + P) * (if Even (e i) ∧ d i = 1
            then wt i * (-1 : ℚ) ^ (e i / 2) else 0)
        - (P + Q) * (if Odd (e i) ∧ d i = 0
            then wt i * (-1 : ℚ) ^ ((e i + 1) / 2) else 0)
        - (P - Q) * (if Odd (e i) ∧ d i = 1
            then wt i * (-1 : ℚ) ^ ((e i + 1) / 2) else 0) := by
    intro i hi
    rcases hd i hi with hd0 | hd1
    · by_cases he : Even (e i)
      · have hno : ¬ Odd (e i) := by
          obtain ⟨r, hr⟩ := he
          rintro ⟨k, hk⟩
          omega
        simp [signedCoeff, he, hno, hd0]
        ring
      · have ho : Odd (e i) := Nat.not_even_iff_odd.mp he
        simp [signedCoeff, he, ho, hd0]
        ring
    · have hd0 : d i ≠ 0 := by omega
      by_cases he : Even (e i)
      · have hno : ¬ Odd (e i) := by
          obtain ⟨r, hr⟩ := he
          rintro ⟨k, hk⟩
          omega
        simp [signedCoeff, he, hno, hd0, hd1]
        ring
      · have ho : Odd (e i) := Nat.not_even_iff_odd.mp he
        simp [signedCoeff, he, ho, hd0, hd1]
        ring
  rw [Finset.sum_congr rfl hpoint]
  simp only [quarterA, quarterB, Finset.sum_filter]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]

/-- Bridge form: if each state's actual next-signed branch sum
equals `signedCoeff` (the explicit per-branch hypothesis), the
total next-signed numerator before exclusions has the quarter-mode
form. -/
theorem quarter_identity_of_branch {ι : Type*} (s : Finset ι)
    (wt branchSigned : ι → ℚ) (e d : ι → ℕ) (P Q : ℚ)
    (hd : ∀ i ∈ s, d i = 0 ∨ d i = 1)
    (hbranch : ∀ i ∈ s, branchSigned i = signedCoeff P Q (e i) (d i)) :
    ∑ i ∈ s, wt i * branchSigned i
      = (Q - P) * quarterA s wt e d 0 + (Q + P) * quarterA s wt e d 1
        - (P + Q) * quarterB s wt e d 0
        - (P - Q) * quarterB s wt e d 1 := by
  have h1 : ∑ i ∈ s, wt i * branchSigned i
      = ∑ i ∈ s, wt i * signedCoeff P Q (e i) (d i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hbranch i hi]
  rw [h1]
  exact quarter_identity s wt e d P Q hd

end MeanKpFluxQuarter
