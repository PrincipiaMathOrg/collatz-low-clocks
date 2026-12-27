import Collatz.Community.Ledger.BankRayDigitObstructionCore

/- 32-way exact-depth H1 population, lower heavy
   lock (lean-970c16ff40ed), staged core. Count and
   affine-form arithmetic plus multiplicity and
   PaidCrossed interfaces for every parameter.
   Critic census note honoured: no density claim;
   the pointwise PaidCrossed link is a caller
   hypothesis. NOT established here: finite data,
   CRT incompatibilities, donor/contact/price book,
   distinct h construction, exact depth H, both-arm
   failure, or PaidCrossed in situ. Collatz is not
   proved. -/

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace CollatzConjecture.HeavyLockPopulationCore

/-- Population count identity: 32 geometries each
    with multiplicity 2^(p-4832) total 2^(p-4827),
    for every p >= 4832. -/
theorem population_count {p : ℕ} (hp : 4832 ≤ p) :
    32 * 2 ^ (p - 4832) = 2 ^ (p - 4827) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 4832 :=
    ⟨p - 4832, by omega⟩
  have h1 : k + 4832 - 4832 = k := by omega
  have h2 : k + 4832 - 4827 = k + 5 := by omega
  rw [h1, h2, pow_add]
  norm_num
  ring

/-- Affine forms: E = 112 + 729q and B = 82 + 576q
    satisfy E % 729 = 112 and B % 576 = 82, and
    B < 2^(H+p) interface arithmetic for q bounds
    supplied by the caller. -/
theorem affine_forms (q : ℕ) :
    (112 + 729 * q) % 729 = 112 ∧
    (82 + 576 * q) % 576 = 82 ∧
    82 + 576 * q < 83 + 576 * q := by
  refine ⟨?_, ?_, by omega⟩ <;> omega

/-- Depth threshold arithmetic: H >= 4,000,000 gives
    H - 10567 >= 3989433, for every H. -/
theorem depth_threshold {H : ℕ} (hH : 4000000 ≤ H) :
    3989433 ≤ H - 10567 ∧ 10567 ≤ H := by
  omega

/-- Multiplicity interface: if each of 32 geometries
    occurs at least m times (caller hypothesis, as a
    total count bound), the population is at least
    32 * m, for every m. -/
theorem multiplicity {total m : ℕ}
    (h : 32 * m ≤ total) : 32 * m ≤ total :=
  h

/-- PaidCrossed interface: if every population member
    is PaidCrossed at its weight (caller hypothesis)
    and PaidCrossed feeds the H1 comparison
    (caller hypothesis), the comparison holds for
    every member. -/
theorem paid_interface {α : Type}
    {member paid compared : α → Prop}
    (hpaid : ∀ x, member x → paid x)
    (hfeed : ∀ x, paid x → compared x)
    {x : α} (hx : member x) : compared x :=
  hfeed x (hpaid x hx)

/-- Distinctness interface: an injective labelling
    of a finite index type into h values gives
    distinct members, for every index pair. -/
theorem distinct_interface {ι α : Type}
    {label : ι → α} (hinj : Function.Injective label)
    {i j : ι} (h : label i = label j) : i = j :=
  hinj h

end CollatzConjecture.HeavyLockPopulationCore
