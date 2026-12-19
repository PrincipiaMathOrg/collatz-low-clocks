import Collatz.Community.Ledger.MinusEightTwoHopParentS
import Collatz.Community.Ledger.MinusEightLoopTemplates
import Collatz.Community.Ledger.MinusEightLowerArmWallet
import Collatz.Community.Ledger.OneFamilyStepBridge

/-! # Status of the −8 family under the sparse Below (consolidation export)

Genuine family: `B = 2^(H+4)·v − 6`, `0 < v < 3^q`, `3^q ∣ B + 8`, `H ≥ 187(q+48)`.
Sparse Below: `TriplingAgreementBelowWith V P B`, `V = OneFamilyChainEndToEnd.V`
(`V c = c` on `S`, `1769481 c` off `S`; in particular `c ≤ V c`).
`Q(B) := P B ↔ P (9B − 1)`. Nothing new is computed here; the landed lemmas are composed.

| q range | Lean statement (this file) | lower arm source | budget |
|---|---|---|---|
| `q ≥ 98` | `minusEight_q_iff_upper`: `Q(B) ↔ (P(9B−1) ↔ P B'')`, `B'' = parent2 B ≈ 0.399 B` | `MinusEightTwoHopLowerArm.lower_arm_below` | discharged: `B' = parent1 B ∈ S` (`MinusEightTwoHopParentS.parent1_family_S`), `5B' < 3B` |
| `q ≥ 110` | `minusEight_q_iff_upper_tower`: `Q(B) ↔ (P(9B−1) ↔ P(9B''−1))` | same, plus `Q(B'')` paid by Below | discharged: `B'' ∈ S` (`parent2_family_S`), `2B'' < B` |
| `55 ≤ q` | `minusEight_q_iff_upper_crossed51`: `Q(B) ↔ (P(9B−1) ↔ P C)`, `C ≈ 0.998 B` | `MinusEightCrossed51.lower_arm_below` | HYPOTHESIS `V C < V B` (S-membership of `C` not landed) |
| `q ≥ 196`, `B ∈ S` | `minusEight_q_iff_upper_wallet`: `Q(B) ↔ (P(9B−1) ↔ P 1)` | `MinusEightLowerArmWallet.q_iff_upper` (−5 cycle laps) | labels from `OneFamilyStepBridge.labels_of_sparse_below` |

Open: the lower arm for `q ∈ 16..54` (only the subclasses of `MinusEightLoopTemplate.templateE0`
/ `templateO3` are covered, unconditionally, with no Below budget for their parent); the upper arm
`P (9B−1) ↔ P B''` (resp. `↔ P C`, `↔ P 1`) in every range.

Credits: the wallet lower arm (`lower_merge`, `lower_iff`, `q_iff_upper`) is by mohammadsteitieh
(`MinusEightLowerArmWallet`), imported unchanged. Two-hop and crossed certificates, parents in `S`:
`MinusEightTwoHopLowerArm`, `MinusEightTwoHopParentS`, `MinusEightLoopTemplates` (part m-f3191c395625).

Proves: the four composed statements `minusEight_q_iff_upper`, `minusEight_q_iff_upper_tower`,
`minusEight_q_iff_upper_crossed51`, `minusEight_q_iff_upper_wallet` listed in the table; the
`crossed51` case carries the explicit hypothesis `V C < V B`.

Connection to Collatz: this is a status and consolidation file, not a proof of the conjecture. It reduces the callback `Q(B)` of the -8 family to its upper arm `P(9B-1) <-> P(...)` in the listed `q` ranges, a step toward `noDivergentOrbit` / `noNontrivialCycle`; the upper arm and the lower arm for `q` in 16..54 remain open.
-/

namespace CollatzConjecture.MinusEightStatus

open MinusEightTwoHopLowerArm

/-- The one-family sparse rank. -/
abbrev V : ℕ → ℕ := OneFamilyChainEndToEnd.V

theorem le_V (n : ℕ) : n ≤ V n := by
  show n ≤ TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests
    196609 n
  unfold TriplingOneFamilySparseRequests.rank
  split <;> omega

theorem V_of_S {c : ℕ} (h : TriplingMersenneSupport.S c) : V c = c := by
  have h' : TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests c = true := h
  exact TriplingOneFamilySparseRequests.rank_at_sparse h'

/-- Small arithmetic helpers, kept out of contexts holding `3^98 ∣ _` (omega would expand it). -/
theorem lt_of_five {a b : ℕ} (h : 5 * a < 3 * b) : a < b := by omega

theorem lt_of_two {a b : ℕ} (h : 2 * a < b) : a < b := by omega

theorem pos_of_mod9 {a : ℕ} (h : a % 9 = 1) : 0 < a := by omega

theorem fam16 (H v : ℕ) (hv : 0 < v) : (2^(H+4)*v - 6) % 16 = 10 := by
  have d : 16 ∣ 2^(H+4)*v := by
    have : (2:ℕ)^(H+4) = 2^H*16 := by rw [pow_add]; norm_num
    rw [this]; exact ⟨2^H*v, by ring⟩
  have pos : 0 < 2^(H+4)*v := by positivity
  obtain ⟨w, hw⟩ := d
  rw [hw] at pos ⊢
  omega

/-- Swap the lower arm inside `Q`. -/
theorem q_iff_of_lower {P : ℕ → Prop} {B L : ℕ} (low : P B ↔ P L) :
    (P B ↔ P (9*B - 1)) ↔ (P (9*B - 1) ↔ P L) :=
  ⟨fun hq => hq.symm.trans low, fun hu => low.trans hu.symm⟩

/-- **Main status theorem (`q ≥ 98`).** On the genuine −8 family, under the sparse Below at `B`,
the comparison `Q(B)` is equivalent to the single upper-arm comparison against the lower
descendant `B'' = parent2 B` (`2B'' < B`). The budget at the intermediate parent is paid by
`parent1 B ∈ S`, so no budget hypothesis is needed. -/
theorem minusEight_q_iff_upper {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (B q H v : ℕ) (fam : B = 2^(H+4)*v - 6) (hq : 98 ≤ q) (hv : 0 < v) (hcap : v < 3^q)
    (hH : 187*(q+48) ≤ H) (h3 : 3^q ∣ B + 8)
    (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P (9*B - 1)) ↔ (P (9*B - 1) ↔ P (parent2 B)) := by
  subst fam
  have h16 := fam16 H v hv
  have h98 : 3^98 ∣ 2^(H+4)*v - 6 + 8 := (Nat.pow_dvd_pow 3 hq).trans h3
  have S1 := MinusEightTwoHopParentS.parent1_family_S q H v hq hv hcap hH h3
  have lt := lt_of_five (parents_affine _ h16 h98).2.2.1
  have budget : V (parent1 (2^(H+4)*v - 6)) < V (2^(H+4)*v - 6) := by
    rw [V_of_S S1]
    exact lt_of_lt_of_le lt (le_V _)
  exact q_iff_of_lower (lower_arm_below hp below _ h16 h98 budget)

/-- **Tower form (`q ≥ 110`).** `B'' ∈ S` and `B'' < B`, so the sparse Below also pays `Q(B'')`:
`Q(B)` is equivalent to comparing the two upper arms `9B − 1` and `9B'' − 1`. -/
theorem minusEight_q_iff_upper_tower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (B q H v : ℕ) (fam : B = 2^(H+4)*v - 6) (hq : 110 ≤ q) (hv : 0 < v) (hcap : v < 3^q)
    (hH : 187*(q+48) ≤ H) (h3 : 3^q ∣ B + 8)
    (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P (9*B - 1)) ↔ (P (9*B - 1) ↔ P (9 * parent2 B - 1)) := by
  have hq98 : 98 ≤ q := le_trans (by norm_num) hq
  have main := minusEight_q_iff_upper hp B q H v fam hq98 hv hcap hH h3 below
  subst fam
  have h16 := fam16 H v hv
  have h98 : 3^98 ∣ 2^(H+4)*v - 6 + 8 := (Nat.pow_dvd_pow 3 hq98).trans h3
  have S2 := MinusEightTwoHopParentS.parent2_family_S q H v hq hv hcap hH h3
  have lt := lt_of_two (parents_affine _ h16 h98).2.2.2
  have r9 : parent2 (2^(H+4)*v - 6) % 9 = 1 := OneFamilyChainEndToEnd.S_mod_nine S2
  have pos : 0 < parent2 (2^(H+4)*v - 6) := pos_of_mod9 r9
  have budget : V (parent2 (2^(H+4)*v - 6)) < V (2^(H+4)*v - 6) := by
    rw [V_of_S S2]
    exact lt_of_lt_of_le lt (le_V _)
  have q2 : P (parent2 (2^(H+4)*v - 6)) ↔ P (9 * parent2 (2^(H+4)*v - 6) - 1) :=
    below _ pos r9 budget
  rw [main]
  exact ⟨fun h => h.trans q2, fun h => h.trans q2.symm⟩

/-- **Crossed form (`q ≥ 55`), budget explicit.** Lower arm via `MinusEightCrossed51`; the
budget `V C < V B` at `C = MinusEightCrossed51.parent B ≈ 0.998 B` is a hypothesis
(it follows from `C ∈ S`, which is not landed). -/
theorem minusEight_q_iff_upper_crossed51 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (B q H v : ℕ) (fam : B = 2^(H+4)*v - 6) (hq : 55 ≤ q) (hv : 0 < v) (h3 : 3^q ∣ B + 8)
    (below : TriplingAgreementBelowWith V P B)
    (budget : V (MinusEightCrossed51.parent B) < V B) :
    (P B ↔ P (9*B - 1)) ↔ (P (9*B - 1) ↔ P (MinusEightCrossed51.parent B)) := by
  have h16 : B % 16 = 10 := by rw [fam]; exact fam16 H v hv
  have h55 : 3^55 ∣ B + 8 := (Nat.pow_dvd_pow 3 hq).trans h3
  exact q_iff_of_lower (MinusEightCrossed51.lower_arm_below hp below B h16 h55 budget)

/-- **Wallet form (`q ≥ 196`, `B ∈ S`)**, by mohammadsteitieh's `MinusEightLowerArmWallet`:
the sparse Below pays the original wallet labels, and `Q(B)` is the upper-arm label. -/
theorem minusEight_q_iff_upper_wallet {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (B q H v : ℕ) (fam : B = 2^(H+4)*v - 6) (hq : 196 ≤ q) (hv : 0 < v) (h3 : 3^q ∣ B + 8)
    (hS : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith V P B) :
    (P B ↔ P (9*B - 1)) ↔ (P (9*B - 1) ↔ P 1) := by
  have h16 : B % 16 = 10 := by rw [fam]; exact fam16 H v hv
  have h196 : 3^196 ∣ B + 8 := (Nat.pow_dvd_pow 3 hq).trans h3
  exact MinusEightLowerArmWallet.q_iff_upper hp B h16 h196
    (fun x px paid => OneFamilyStepBridge.labels_of_sparse_below hp hS below px paid)

#print axioms minusEight_q_iff_upper
#print axioms minusEight_q_iff_upper_tower
#print axioms minusEight_q_iff_upper_crossed51
#print axioms minusEight_q_iff_upper_wallet

end CollatzConjecture.MinusEightStatus
