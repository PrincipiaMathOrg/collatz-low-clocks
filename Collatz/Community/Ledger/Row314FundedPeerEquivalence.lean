/- Funded peer equivalence (lean-948cc6da6a37).
   Classification n-0b16f3c3b0; source note n-d2b0fce1a2.
   Standalone, no imports.

   Plain significance: a "peer" for a blocked arm is an endpoint
   joined to that arm together with a funded path from the endpoint
   to 1 whose budget does not exceed the buyer's original budget.
   Under the two wallet facts that funded paths are monotone in
   budget and concatenate across a join, such a peer exists iff
   the blocked arm itself has a funded path at the original
   budget.  Hence, if genuine buyers are exactly obstructed from
   having that funded path, a peer for every genuine buyer is
   equivalent to there being no genuine buyer at all.  The wallet
   facts and the genuine obstruction are explicit hypotheses here;
   instantiating them at the landed definitions, and exhibiting
   any peer, remain separate.  No callback is discharged. -/
namespace Row314FundedPeerEquivalence

/-- A funded peer for buyer `b`: an endpoint `y` joined to the
    blocked arm `arm b`, with a funded path `Path B' y 1` at some
    budget `B'` not exceeding the original budget `old b`. -/
def Peer1 (old : Nat → Nat) (Path : Nat → Nat → Nat → Prop)
    (Join : Nat → Nat → Prop) (arm : Nat → Nat) (b : Nat) : Prop :=
  ∃ y B', Join (arm b) y ∧ Path B' y 1 ∧ B' ≤ old b

/-- Wallet hypotheses, stated explicitly: joins are reflexive,
    funded paths are monotone in budget, and a funded path
    concatenates across a join. -/
structure WalletFacts (Path : Nat → Nat → Nat → Prop)
    (Join : Nat → Nat → Prop) : Prop where
  join_refl : ∀ x, Join x x
  path_mono : ∀ {B' B y}, B' ≤ B → Path B' y 1 → Path B y 1
  join_path : ∀ {B x y}, Join x y → Path B y 1 → Path B x 1

/-- Peer exists iff the blocked arm itself is funded at the
    original budget. -/
theorem peer1_iff {old : Nat → Nat} {Path : Nat → Nat → Nat → Prop}
    {Join : Nat → Nat → Prop} {arm : Nat → Nat}
    (facts : WalletFacts Path Join) (b : Nat) :
    Peer1 old Path Join arm b ↔ Path (old b) (arm b) 1 := by
  constructor
  · rintro ⟨y, B', hjoin, hpath, hle⟩
    exact facts.join_path hjoin (facts.path_mono hle hpath)
  · intro hpath
    exact ⟨arm b, old b, facts.join_refl (arm b), hpath, Nat.le_refl _⟩

/-- If genuine buyers have no funded blocked-arm path at the
    original budget, a peer excludes genuineness. -/
theorem not_genuine_of_peer1 {old : Nat → Nat}
    {Path : Nat → Nat → Nat → Prop} {Join : Nat → Nat → Prop}
    {arm : Nat → Nat} {Genuine : Nat → Prop}
    (facts : WalletFacts Path Join)
    (obstruction : ∀ b, Genuine b → ¬ Path (old b) (arm b) 1)
    {b : Nat} (hpeer : Peer1 old Path Join arm b) : ¬ Genuine b :=
  fun hg => obstruction b hg ((peer1_iff facts b).mp hpeer)

/-- A peer for every genuine buyer iff there is no genuine buyer.
    The forward direction is the content: uniform peer payment
    does not weaken the genuine-source obstruction, it restates
    its emptiness. -/
theorem peer_for_all_genuine_iff {old : Nat → Nat}
    {Path : Nat → Nat → Nat → Prop} {Join : Nat → Nat → Prop}
    {arm : Nat → Nat} {Genuine : Nat → Prop}
    (facts : WalletFacts Path Join)
    (obstruction : ∀ b, Genuine b → ¬ Path (old b) (arm b) 1) :
    (∀ b, Genuine b → Peer1 old Path Join arm b) ↔
      ¬ ∃ b, Genuine b := by
  constructor
  · intro hpeer ⟨b, hg⟩
    exact not_genuine_of_peer1 facts obstruction (hpeer b hg) hg
  · intro hnone b hg
    exact absurd ⟨b, hg⟩ hnone

/-- Scale arithmetic for the helper form: an endpoint strictly
    below the `2^n`-scaled buyer size lies at or below the
    floored quotient. -/
theorem le_div_of_pow_mul_lt {y b n : Nat} (h : 2 ^ n * y < b) :
    y ≤ b / 2 ^ n := by
  have hpos : 0 < 2 ^ n := Nat.pow_pos (show (0 : Nat) < 2 by decide)
  rw [Nat.le_div_iff_mul_le hpos]
  have h' : y * 2 ^ n < b := by
    rw [Nat.mul_comm] at h
    exact h
  omega

/-- Helper form: a joined endpoint `y` with `2^n * y < b` and a
    funded path at budget `actualRate * 196609 * y`, where the
    scaled rate at the floored quotient already fits the original
    budget, gives a peer.  The buyer shape `b = 82 + 576 * q` is
    recorded as a hypothesis; the arithmetic uses only the scale
    bounds. -/
theorem peer1_of_scaled_endpoint {old : Nat → Nat}
    {Path : Nat → Nat → Nat → Prop} {Join : Nat → Nat → Prop}
    {arm : Nat → Nat} {b q y n actualRate : Nat}
    (_hb : b = 82 + 576 * q)
    (hjoin : Join (arm b) y)
    (hsmall : 2 ^ n * y < b)
    (hpath : Path (actualRate * 196609 * y) y 1)
    (hscale : actualRate * 196609 * (b / 2 ^ n) ≤ old b) :
    Peer1 old Path Join arm b := by
  have hy : y ≤ b / 2 ^ n := le_div_of_pow_mul_lt hsmall
  have hbudget : actualRate * 196609 * y ≤ old b :=
    Nat.le_trans (Nat.mul_le_mul_left _ hy) hscale
  exact ⟨y, actualRate * 196609 * y, hjoin, hpath, hbudget⟩

/-- Contrapositive at genuine buyers: under the genuine
    obstruction, no joined scaled endpoint as above can exist. -/
theorem genuine_no_scaled_endpoint {old : Nat → Nat}
    {Path : Nat → Nat → Nat → Prop} {Join : Nat → Nat → Prop}
    {arm : Nat → Nat} {Genuine : Nat → Prop}
    (facts : WalletFacts Path Join)
    (obstruction : ∀ b, Genuine b → ¬ Path (old b) (arm b) 1)
    {b q y n actualRate : Nat} (hg : Genuine b)
    (hb : b = 82 + 576 * q) :
    ¬ (Join (arm b) y ∧ 2 ^ n * y < b ∧
        Path (actualRate * 196609 * y) y 1 ∧
        actualRate * 196609 * (b / 2 ^ n) ≤ old b) := by
  rintro ⟨hjoin, hsmall, hpath, hscale⟩
  exact not_genuine_of_peer1 facts obstruction
    (peer1_of_scaled_endpoint hb hjoin hsmall hpath hscale) hg

#print axioms peer1_iff
#print axioms peer_for_all_genuine_iff
#print axioms peer1_of_scaled_endpoint
#print axioms genuine_no_scaled_endpoint

end Row314FundedPeerEquivalence
