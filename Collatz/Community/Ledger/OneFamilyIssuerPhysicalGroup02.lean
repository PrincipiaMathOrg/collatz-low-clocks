import Collatz.Community.Ledger.OneFamilyIssuerPhysicalPaths
import Collatz.Community.Ledger.OneFamilyFundedIssuer9235
import Collatz.Community.Ledger.OneFamilyFundedIssuer9242
import Collatz.Community.Ledger.OneFamilyFundedIssuer9245
import Collatz.Community.Ledger.OneFamilyFundedIssuer9273
import Collatz.Community.Ledger.OneFamilyFundedIssuer9274
import Collatz.Community.Ledger.OneFamilyFundedIssuer9319
import Collatz.Community.Ledger.OneFamilyFundedIssuer9598

namespace CollatzConjecture.OneFamilyIssuerPhysicalPaths
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd OneFamilySparseIssuerLabels OneFamilyIssuerPayment
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open OneFamilyFundedIssuer9235

theorem physical9235 (j : ℕ) : Physical filing9235 j := by
  let B := buyer filing9235 j
  let N : ℕ := 1
  have up : 9*B-1=(58141120985+43486543872*j) := by dsimp[B,buyer,filing9235];omega

  have arm0_0 : Evidence B N (6460124554+4831838208*j) (23392+17496*j) := contact B N 6460124554 4831838208 26 23392 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (23392+17496*j) 1 := local_interval filing9235 23392 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (58141120985+43486543872*j) (5684255+4251528*j) := contact B N 58141120985 43486543872 26 5684255 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (665371+497664*j) (5684255+4251528*j) := contact B N 665371 497664 8 5684255 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9235 (k : ℕ) (selected : ∃ c ∈ receipts9235, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9235 k)) : Q P (buyer filing9235 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9235 k (physical9235 k) c
    (List.all_eq_true.mp checked9235 c mem) h inv below

#print axioms original9235
end

section
open OneFamilyFundedIssuer9242

theorem physical9242 (j : ℕ) : Physical filing9242 j := by
  let B := buyer filing9242 j
  let N : ℕ := 1
  have up : 9*B-1=(79884392921+43486543872*j) := by dsimp[B,buyer,filing9242];omega

  have arm0_0 : Evidence B N (8876043658+4831838208*j) (32140+17496*j) := contact B N 8876043658 4831838208 26 32140 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (32140+17496*j) 1 := local_interval filing9242 32140 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (79884392921+43486543872*j) (7810019+4251528*j) := contact B N 79884392921 43486543872 26 7810019 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (914203+497664*j) (7810019+4251528*j) := contact B N 914203 497664 8 7810019 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9242 (k : ℕ) (selected : ∃ c ∈ receipts9242, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9242 k)) : Q P (buyer filing9242 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9242 k (physical9242 k) c
    (List.all_eq_true.mp checked9242 c mem) h inv below

#print axioms original9242
end

section
open OneFamilyFundedIssuer9245

theorem physical9245 (j : ℕ) : Physical filing9245 j := by
  let B := buyer filing9245 j
  let N : ℕ := 1
  have up : 9*B-1=(69012756953+43486543872*j) := by dsimp[B,buyer,filing9245];omega

  have arm0_0 : Evidence B N (7668084106+4831838208*j) (27766+17496*j) := contact B N 7668084106 4831838208 26 27766 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (27766+17496*j) 1 := local_interval filing9245 27766 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (69012756953+43486543872*j) (6747137+4251528*j) := contact B N 69012756953 43486543872 26 6747137 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (789787+497664*j) (6747137+4251528*j) := contact B N 789787 497664 8 6747137 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9245 (k : ℕ) (selected : ∃ c ∈ receipts9245, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9245 k)) : Q P (buyer filing9245 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9245 k (physical9245 k) c
    (List.all_eq_true.mp checked9245 c mem) h inv below

#print axioms original9245
end

section
open OneFamilyFundedIssuer9273

theorem physical9273 (j : ℕ) : Physical filing9273 j := by
  let B := buyer filing9273 j
  let N : ℕ := 1
  have up : 9*B-1=(74448574937+43486543872*j) := by dsimp[B,buyer,filing9273];omega

  have arm0_0 : Evidence B N (8272063882+4831838208*j) (29953+17496*j) := contact B N 8272063882 4831838208 26 29953 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (29953+17496*j) 1 := local_interval filing9273 29953 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (74448574937+43486543872*j) (7278578+4251528*j) := contact B N 74448574937 43486543872 26 7278578 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (851995+497664*j) (7278578+4251528*j) := contact B N 851995 497664 8 7278578 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9273 (k : ℕ) (selected : ∃ c ∈ receipts9273, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9273 k)) : Q P (buyer filing9273 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9273 k (physical9273 k) c
    (List.all_eq_true.mp checked9273 c mem) h inv below

#print axioms original9273
end

section
open OneFamilyFundedIssuer9274

theorem physical9274 (j : ℕ) : Physical filing9274 j := by
  let B := buyer filing9274 j
  let N : ℕ := 1
  have up : 9*B-1=(52705303001+43486543872*j) := by dsimp[B,buyer,filing9274];omega

  have arm0_0 : Evidence B N (5856144778+4831838208*j) (21205+17496*j) := contact B N 5856144778 4831838208 26 21205 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (21205+17496*j) 1 := local_interval filing9274 21205 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (52705303001+43486543872*j) (5152814+4251528*j) := contact B N 52705303001 43486543872 26 5152814 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (603163+497664*j) (5152814+4251528*j) := contact B N 603163 497664 8 5152814 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9274 (k : ℕ) (selected : ∃ c ∈ receipts9274, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9274 k)) : Q P (buyer filing9274 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9274 k (physical9274 k) c
    (List.all_eq_true.mp checked9274 c mem) h inv below

#print axioms original9274
end

section
open OneFamilyFundedIssuer9319

theorem physical9319 (j : ℕ) : Physical filing9319 j := by
  let B := buyer filing9319 j
  let N : ℕ := 1
  have up : 9*B-1=(80287044569+43486543872*j) := by dsimp[B,buyer,filing9319];omega

  have arm0_0 : Evidence B N (8920782730+4831838208*j) (32302+17496*j) := contact B N 8920782730 4831838208 26 32302 17496 j (by decide +kernel)

  have arm0_1 : Evidence B N (32302+17496*j) 1 := local_interval filing9319 32302 17496 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (80287044569+43486543872*j) (8830559+4782969*j) := contact B N 80287044569 43486543872 29 8830559 4782969 j (by decide +kernel)

  have arm1_1 : Evidence B N (918811+497664*j) (8830559+4782969*j) := contact B N 918811 497664 11 8830559 4782969 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9319 (k : ℕ) (selected : ∃ c ∈ receipts9319, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9319 k)) : Q P (buyer filing9319 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9319 k (physical9319 k) c
    (List.all_eq_true.mp checked9319 c mem) h inv below

#print axioms original9319
end

section
open OneFamilyFundedIssuer9598

theorem physical9598 (j : ℕ) : Physical filing9598 j := by
  let B := buyer filing9598 j
  let N : ℕ := 1
  have up : 9*B-1=(30308968889+16307453952*j) := by dsimp[B,buyer,filing9598];omega

  have arm0_0 : Evidence B N (3367663210+1811939328*j) (16259+8748*j) := contact B N 3367663210 1811939328 24 16259 8748 j (by decide +kernel)

  have arm0_1 : Evidence B N (16259+8748*j) 1 := local_interval filing9598 16259 8748 j (by decide) (by decide) (by decide)

  have arm1_0 : Evidence B N (30308968889+16307453952*j) (7901873+4251528*j) := contact B N 30308968889 16307453952 23 7901873 4251528 j (by decide +kernel)

  have arm1_1 : Evidence B N (924955+497664*j) (7901873+4251528*j) := contact B N 924955 497664 8 7901873 4251528 j (by decide +kernel)

  apply Or.inl
  change _ ∧ Evidence B N (9*B-1) _
  rw [up]
  exact ⟨(arm0_0.join arm0_1),(arm1_0.join arm1_1.flip)⟩

theorem original9598 (k : ℕ) (selected : ∃ c ∈ receipts9598, reads c k)
    {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer filing9598 k)) : Q P (buyer filing9598 k) := by
  obtain ⟨c,mem,h⟩ := selected
  exact OneFamilyIssuerPhysicalPaths.original filing9598 k (physical9598 k) c
    (List.all_eq_true.mp checked9598 c mem) h inv below

#print axioms original9598
end
end CollatzConjecture.OneFamilyIssuerPhysicalPaths
