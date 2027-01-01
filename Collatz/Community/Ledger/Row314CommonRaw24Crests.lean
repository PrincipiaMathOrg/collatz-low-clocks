import Collatz.Community.Ledger.Row314CommonWindowOriginal

namespace CollatzConjecture.Row314CommonRaw24Crests
open Function
open Row314Common13Original (sourceIndex)
open Row314RegisteredCarryCharts (source)
open Row314DirectAffineCoupons (val)
open Row314SignedCarryBuyer (Crest Sign)
open Row314CommonRawOriginal (Paid)

private theorem terminal {x : Nat} (residue : (x+1)%8 = 2) : Crest x 3 ∧ ¬Crest x 1 := by
  constructor
  · exact ⟨1,(x+1)/2, by norm_num; omega, by omega, by norm_num; omega⟩
  · rintro ⟨e,m,eqn,odd,mark⟩
    cases e with
    | zero => simp at eqn; omega
    | succ e =>
      cases e with
      | zero => norm_num at eqn mark; omega
      | succ e =>
        have divides : 4 ∣ x+1 := by
          refine ⟨2^e*m, ?_⟩
          rw [eqn, pow_succ, pow_succ]
          ring
        omega

theorem lower (v : Nat) :
    let head := shortcutStep^[24] (val source (sourceIndex v))
    Crest head 3 ∧ ¬Crest head 1 := by
  dsimp only
  apply terminal
  change ((shortcutStep^[24]) (273737926450 + 990677827584 * sourceIndex v) + 1) % 8 = 2
  rw [Row314AffineWordReplay.sound 24 273737926450 990677827584
    107049617 387420489 (by decide +kernel)]
  unfold sourceIndex
  omega

theorem upper (v : Nat) :
    let head := shortcutStep^[24] (9*val source (sourceIndex v)-1)
    Crest head 3 ∧ ¬Crest head 1 := by
  dsimp only
  apply terminal
  have form : 9 * val source (sourceIndex v) - 1 =
      2463641338049 + 8916100448256 * sourceIndex v := by
    unfold val source
    omega
  rw [form, Row314AffineWordReplay.sound 24 2463641338049 8916100448256
    234117510857 847288609443 (by decide +kernel)]
  unfold sourceIndex
  omega

/-- Pay every common lift from a signed original grant on the same raw source progression. -/
theorem lift (r m a b : Nat) (first : sourceIndex r = a+m*b)
    (sign : Sign) (applicable : sign ≠ .minus)
    (original : ∀ j, sign.Admits (shortcutStep^[24] (9*val source (a+m*j)-1)) → Paid (a+m*j))
    (k : Nat) : Paid (sourceIndex (r+m*k)) := by
  have addr : sourceIndex (r+m*k) = a + m*(b+65536*k) := by
    calc
      _ = sourceIndex r + m*(65536*k) := by unfold sourceIndex; ring
      _ = _ := by rw [first]; ring
  have crest := (upper (r+m*k)).1
  rw [addr] at crest ⊢
  apply original
  cases sign with
  | minus => exact False.elim (applicable rfl)
  | zero => trivial
  | plus => exact crest

#print axioms lower
#print axioms upper
#print axioms lift
end CollatzConjecture.Row314CommonRaw24Crests
