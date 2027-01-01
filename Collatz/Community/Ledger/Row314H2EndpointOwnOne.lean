/- h2 endpoint OwnOne dead lift and cost window (lean-215c9d9ddfaf).
   Source n-d57d3523aa, classification n-0b16f3c3b0.
   Standalone, no imports.

   Endpoint y(k) = 19666 + 1259712*k always has y % 576 = 82.
   The dead OwnOne lift is exactly k = 205 mod 256, equivalently
   y % 147456 = 65170.  Foot/Floor/old-cost conclusions are stated
   with explicit interface hypotheses, as in the part goal; this
   file does not discharge any callback. -/
namespace Row314H2EndpointOwnOne

def y (k : Nat) : Nat := 19666 + 1259712 * k

/-- Landed OwnOne shape: `b % 576 = 82 ∧ b % 147456 ≠ 65170`. -/
def OwnOneShape (b : Nat) : Prop := b % 576 = 82 ∧ b % 147456 ≠ 65170

theorem y_mod576 (k : Nat) : y k % 576 = 82 := by
  unfold y
  omega

theorem y_mod147456_eq_iff (k : Nat) :
    y k % 147456 = 65170 ↔ k % 256 = 205 := by
  unfold y
  omega

theorem not_ownOneShape_of_k_mod256 (k : Nat) (hk : k % 256 = 205) :
    ¬ OwnOneShape (y k) := by
  unfold OwnOneShape
  rw [(y_mod147456_eq_iff k).mpr hk]
  omega

theorem ownOneShape_of_k_mod256_ne (k : Nat) (hk : k % 256 ≠ 205) :
    OwnOneShape (y k) := by
  refine ⟨y_mod576 k, ?_⟩
  intro h
  exact hk ((y_mod147456_eq_iff k).mp h)

/-- Cost-window interface: terminal bound, old-cost bound, and
    not-Foot/not-Floor are explicit hypotheses supplied by landed
    bounds interfaces at the actual caller. -/
theorem cost_window {k parent : Nat} {Foot Floor : Nat → Prop}
    (hk : k % 256 = 205)
    (hparent : parent ≤ 5 * y k)
    (hold : 2 ^ 35 * parent ≤ y k)
    (hfoot : ¬ Foot (y k))
    (hfloor : ¬ Floor (y k)) :
    ¬ OwnOneShape (y k) ∧ parent ≤ 5 * y k ∧
      2 ^ 35 * parent ≤ y k ∧ ¬ Foot (y k) ∧ ¬ Floor (y k) :=
  ⟨not_ownOneShape_of_k_mod256 k hk, hparent, hold, hfoot, hfloor⟩

#print axioms y_mod576
#print axioms y_mod147456_eq_iff
#print axioms not_ownOneShape_of_k_mod256
#print axioms ownOneShape_of_k_mod256_ne
#print axioms cost_window

end Row314H2EndpointOwnOne
