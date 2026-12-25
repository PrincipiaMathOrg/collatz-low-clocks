import Collatz.Community.Ledger.MeetingExistenceCore

/- Arbitrary-delay row-zero transfer, arithmetic slice
   (lean-6460230c7b54, n-90342a5c48).
   Row-zero parameter arithmetic only.  Ray construction,
   SourceRule, Live/Q identification, and the meeting
   instantiation remain explicit unproved inputs;
   remainder released open. -/

namespace RowZeroTransferCore

/-- Row-zero parameters: c = 10 + 144 (s+1), B = 10 + 144 k
    with c < B give s + 1 < k, and the arms a = 4c - 1,
    b = 4B - 1 satisfy a < b and a ≡ b ≡ 3 (mod 4) in the
    form a + 1 = 4c, b + 1 = 4B. -/
theorem row_zero_params {s k : Nat}
    (h : 10 + 144 * (s + 1) < 10 + 144 * k) :
    s + 1 < k ∧
    4 * (10 + 144 * (s + 1)) - 1 < 4 * (10 + 144 * k) - 1 ∧
    (4 * (10 + 144 * (s + 1)) - 1) + 1 = 4 * (10 + 144 * (s + 1)) ∧
    (4 * (10 + 144 * k) - 1) + 1 = 4 * (10 + 144 * k) := by
  omega

/-- Smaller-buyer gap: B - c = 144 * (k - (s+1)) ≥ 144. -/
theorem row_zero_gap {s k : Nat} (h : s + 1 < k) :
    144 ≤ (10 + 144 * k) - (10 + 144 * (s + 1)) := by
  omega

/-- Priced-iterate bound arithmetic: a price at most
    B / 196609 in integer form, 196609 * p ≤ B, gives
    p < B for B ≥ 1, and p ≤ B / 1000 in the weaker form
    1000 * p ≤ B whenever 196609 * p ≤ B and p ≥ 0. -/
theorem priced_bound {p B : Nat} (hB : 1 ≤ B)
    (hp : 196609 * p ≤ B) :
    p < B ∧ 1000 * p ≤ B := by
  constructor <;> omega

/-- Arbitrary delay: clocks u ≥ v decompose as u = v + d,
    so a meeting at clocks (u, v) is a meeting after a
    delay of d = u - v extra steps on the smaller arm. -/
theorem delay_decomp {u v : Nat} (h : v ≤ u) :
    ∃ d, u = v + d ∧ d = u - v :=
  ⟨u - v, by omega, rfl⟩

/-- Assembly with ray construction, SourceRule, and
    Live/Q identification explicit. -/
theorem package
    (rayConstruction sourceRule liveQId : Prop)
    (hr : rayConstruction) (hs : sourceRule) (hl : liveQId)
    {s k : Nat} (h : 10 + 144 * (s + 1) < 10 + 144 * k) :
    rayConstruction ∧ sourceRule ∧ liveQId ∧ s + 1 < k :=
  ⟨hr, hs, hl, (row_zero_params h).1⟩

end RowZeroTransferCore
