import Collatz.Community.Ledger.NativeUpperPathAPI

/-!
Tier2 root bridge implies Tier1 join before depth 65, H16 r=12 family.

Source formulation (note n-528db217ce, section 2; note n-78112c595c):
buyer `B(z) = 61761185959157074 + 77998046721343488*z`, depth-64 prefixes
`p1 = 4838700817889911806`, `p2 = 14062072854744687614 = p1 + 2^63`.
Tier2 is the root-to-root hypothesis: helper `c` meets `B` and `9c-1`
meets `9B-1` on the cylinder `z = p + 2^64*u` (or crossed orientation).
Tier1 is the conclusion that the `c` arm labels at the depth-64 node lie
in the lower resp. upper root components, hence join before depth 65.

In landed Lean terms, `Meets` on the cylinder is
`NativeUpperPathAPI.Match p 64`, and deterministic label advance for
shortcut-invariant `P` is `NativeUpperPathAPI.agree`. This file proves
the composition: Tier2 matches (both arms, direct or crossed) transfer
the buyer comparison `Q P (B z)` to the helper comparison `Q P (c z)`,
which is the label join used by `NativeUpperPathAPI.Wallet` and hence
by `NativeProfileFlow.Supported`.

Unproved links not discharged here: recovery of the r=12 pool and its
17-label component sets at p1/p2, existence of an explicit helper
satisfying the Match hypotheses, the norm computations
`norm(B) = (39616473624303226, 3^35)`, `norm(9B-1) = (3208934363568560927, 3^39)`,
and the price audit. The Match hypotheses are taken as explicit
Tier2 inputs; nothing is weakened and no new axiom is introduced.
-/

namespace CollatzConjecture.Tier2RootBridgeH16

open NativeUpperPathAPI

/-- H16 r=12 buyer constant term. -/
def B0 : ℕ := 61761185959157074

/-- H16 r=12 buyer slope; `2^26 * 3^19`. -/
def B1 : ℕ := 77998046721343488

/-- Depth-64 prefix p1. -/
def p1 : ℕ := 4838700817889911806

/-- Depth-64 prefix p2. -/
def p2 : ℕ := 14062072854744687614

/-- The two remaining depth-64 prefixes differ by `2^63`. -/
theorem p2_eq_p1_add : p2 = p1 + 2 ^ 63 := rfl

/-- p1 is a depth-64 prefix. -/
theorem p1_lt : p1 < 2 ^ 64 := by unfold p1; decide

/-- p2 is a depth-64 prefix. -/
theorem p2_lt : p2 < 2 ^ 64 := by unfold p2; decide

/-- Buyer form with H16 coefficients; the exponent offset `e` is the
Tier2 input carried by `NativeUpperPathAPI.Form.e`. -/
def buyerForm (e : ℕ) : Form := ⟨B0, B1, e⟩

theorem buyerForm_pos (e : ℕ) : 0 < (buyerForm e).a := by
  show (0 : ℕ) < 61761185959157074
  decide

/-- Tier2 (direct orientation) gives agreement of both arms on the
whole depth-64 cylinder `z = p + 2^64*u`, for every shortcut-invariant
label `P`. This is the deterministic label advance from roots to the
depth-64 node and all its descendants. -/
theorem agree_both_direct {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {p : ℕ} {c b : Form}
    (hlo : Match p 64 c b) (hhi : Match p 64 (upper c) (upper b)) (u : ℕ) :
    (P (value c (p + 2 ^ 64 * u)) ↔ P (value b (p + 2 ^ 64 * u))) ∧
    (P (value (upper c) (p + 2 ^ 64 * u)) ↔ P (value (upper b) (p + 2 ^ 64 * u))) :=
  ⟨agree inv hlo u, agree inv hhi u⟩

/-- Tier2 (crossed orientation) gives agreement of the crossed arms on
the depth-64 cylinder. -/
theorem agree_both_crossed {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {p : ℕ} {c b : Form}
    (hlo : Match p 64 c (upper b)) (hhi : Match p 64 (upper c) b) (u : ℕ) :
    (P (value c (p + 2 ^ 64 * u)) ↔ P (value (upper b) (p + 2 ^ 64 * u))) ∧
    (P (value (upper c) (p + 2 ^ 64 * u)) ↔ P (value b (p + 2 ^ 64 * u))) :=
  ⟨agree inv hlo u, agree inv hhi u⟩

/-- Join before depth 65, direct orientation: if the helper meets the
buyer on both arms at depth 64 (Tier2) and the buyer comparison
`Q P (B z)` holds on the cylinder, then the helper comparison
`Q P (c z)` holds there. In particular the helper arm labels lie in
the lower resp. upper root components at the depth-64 node. -/
theorem join_direct {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {p : ℕ} {c b : Form} (hc : 0 < c.a) (hb : 0 < b.a)
    (hlo : Match p 64 c b) (hhi : Match p 64 (upper c) (upper b)) (u : ℕ)
    (hq : Q P (value b (p + 2 ^ 64 * u))) :
    Q P (value c (p + 2 ^ 64 * u)) := by
  have h1 := agree inv hlo u
  have h2 := agree inv hhi u
  rw [upper_value hc, upper_value hb] at h2
  exact h1.trans (hq.trans h2.symm)

/-- Join before depth 65, crossed orientation: if the helper meets the
buyer's upper arm and its own upper arm meets the buyer (Tier2 crossed),
then `Q P (B z)` transfers to `Q P (c z)` on the depth-64 cylinder. -/
theorem join_crossed {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {p : ℕ} {c b : Form} (hc : 0 < c.a) (hb : 0 < b.a)
    (hlo : Match p 64 c (upper b)) (hhi : Match p 64 (upper c) b) (u : ℕ)
    (hq : Q P (value b (p + 2 ^ 64 * u))) :
    Q P (value c (p + 2 ^ 64 * u)) := by
  have h1 := agree inv hlo u
  have h2 := agree inv hhi u
  rw [upper_value hb] at h1
  rw [upper_value hc] at h2
  exact h1.trans (hq.symm.trans h2.symm)

/-- H16 specialization, direct orientation, at either remaining
depth-64 prefix `p1` or `p2`: a helper `c(z) = alpha + beta*z`
satisfying the Tier2 matches against the H16 buyer joins before
depth 65, i.e. its comparison follows from the buyer's comparison
for every shortcut-invariant `P` and every `u`. -/
theorem h16_join_direct {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {alpha beta eC eB p : ℕ} (hapos : 0 < alpha)
    (_hp : p = p1 ∨ p = p2)
    (hlo : Match p 64 ⟨alpha, beta, eC⟩ (buyerForm eB))
    (hhi : Match p 64 (upper ⟨alpha, beta, eC⟩) (upper (buyerForm eB)))
    (u : ℕ) (hq : Q P (value (buyerForm eB) (p + 2 ^ 64 * u))) :
    Q P (value ⟨alpha, beta, eC⟩ (p + 2 ^ 64 * u)) :=
  join_direct inv hapos (buyerForm_pos eB) hlo hhi u hq

/-- H16 specialization, crossed orientation, at either remaining
depth-64 prefix `p1` or `p2`. -/
theorem h16_join_crossed {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {alpha beta eC eB p : ℕ} (hapos : 0 < alpha)
    (_hp : p = p1 ∨ p = p2)
    (hlo : Match p 64 ⟨alpha, beta, eC⟩ (upper (buyerForm eB)))
    (hhi : Match p 64 (upper ⟨alpha, beta, eC⟩) (buyerForm eB))
    (u : ℕ) (hq : Q P (value (buyerForm eB) (p + 2 ^ 64 * u))) :
    Q P (value ⟨alpha, beta, eC⟩ (p + 2 ^ 64 * u)) :=
  join_crossed inv hapos (buyerForm_pos eB) hlo hhi u hq

/-- The depth-64 node itself (`u = 0`): Tier2 matches at `p`
already join at the node, before depth 65. -/
theorem h16_join_node {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    {alpha beta eC eB p : ℕ} (hapos : 0 < alpha)
    (hp : p = p1 ∨ p = p2)
    (hlo : Match p 64 ⟨alpha, beta, eC⟩ (buyerForm eB))
    (hhi : Match p 64 (upper ⟨alpha, beta, eC⟩) (upper (buyerForm eB)))
    (hq : Q P (value (buyerForm eB) p)) :
    Q P (value ⟨alpha, beta, eC⟩ p) := by
  have h := h16_join_direct inv hapos hp hlo hhi 0 (by simpa using hq)
  simpa using h

end CollatzConjecture.Tier2RootBridgeH16
