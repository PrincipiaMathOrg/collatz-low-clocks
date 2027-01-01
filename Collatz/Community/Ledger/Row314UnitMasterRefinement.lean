import Collatz.Community.Ledger.HeightOneTernaryRefinement
import Collatz.Community.Ledger.Row314OriginalUniversalFloor
import Collatz.Community.Ledger.Row314SharperInterval

/-! Actual original buyers on ternary refinements. The arithmetic of the two
incoming paths is HeightOneTernaryRefinement.both_ports. The earlier
Row314TernaryRefinement.every_progression uses its sharper 1029-bit interval
on buyers 82 + 576*t. Here the global old-price interval handles any positive
unit start of a nonconstant affine buyer, including the 1 + 9*n master. -/
namespace CollatzConjecture.Row314UnitMasterRefinement
open Function HeightOneTernaryRefinement
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

/-- The induction budget is the original buyer's very own price. -/
def Funded (B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → Below old P B → Q P B

private theorem incoming_label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {B X t : ℕ} (below : Below old P B) (atX : IncomingAt 2131 t B X) : P X ↔ P 1 := by
  obtain ⟨Y, py, fee, path⟩ := atX.input
  have budget : Row314SharperInterval.A * (196609 * Y) ≤ old B := calc
    _ = (Row314SharperInterval.A * 196609) * Y := by ring
    _ ≤ 2 ^ 2131 * Y := Nat.mul_le_mul_right Y Row314SharperInterval.arithmetic.2.2.2
    _ ≤ B := fee
    _ ≤ old B := Row314OriginalUniversalFloor.original_floor B
  have low : P Y ↔ P 1 :=
    Row314SharperInterval.interval Row314SharperInterval.old inv budget below Y py (Nat.le_refl _)
  have along (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n generalizing x with
    | zero => exact Iff.rfl
    | succ n ih => rw [iterate_succ_apply]; exact (inv x).trans (ih (shortcutStep x))
  have label := along t Y
  rw [path] at label
  exact label.symm.trans low

theorem original_payment {B l u : ℕ} (left : IncomingAt 2131 l B B)
    (right : IncomingAt 2131 u B (9 * B - 1)) : Funded B := by
  intro P inv below
  exact (incoming_label inv below left).trans (incoming_label inv below right).symm

/-- On the emitted subprogression, both physical clocks are chosen before the lift. -/
theorem every_progression (c d : ℕ) (pc : 0 < c) (uc : c % 3 ≠ 0) (pd : 0 < d) :
    ∃ h r, r < 3 ^ h ∧ ∃ l u, ∀ j,
      let B := c + d * (r + 3 ^ h * j)
      IncomingAt 2131 l B B ∧ IncomingAt 2131 u B (9 * B - 1) ∧ Funded B := by
  obtain ⟨e,g,eqn,ug⟩ := factor_stride d pd
  obtain ⟨r,hr,l,u,all⟩ := both_ports c g e 2131 pc uc ug
  refine ⟨width e 2131, r, hr, l, u, ?_⟩
  intro j
  rw [eqn]
  obtain ⟨left,right⟩ := all j
  exact ⟨left, right, original_payment left right⟩

/-- For any input arithmetic progression, choose one full pure-ternary
subprogression in its local parameter. All natural lifts include zero. -/
def OnRefinements (S : ℕ → Prop) : Prop :=
  ∀ a d : ℕ, 0 < d → ∃ h r : ℕ, r < 3 ^ h ∧ ∀ j, S (a + d * (r + 3 ^ h * j))

theorem affine_row (c d : ℕ) (pc : 0 < c) (pd : 0 < d)
    (units : ∀ t, (c + d * t) % 3 ≠ 0) : OnRefinements (fun n => Funded (c + d * n)) := by
  intro a f pf
  obtain ⟨h,r,hr,l,u,all⟩ := every_progression (c + d * a) (d * f)
    (by omega) (units a) (Nat.mul_pos pd pf)
  refine ⟨h, r, hr, ?_⟩
  intro j
  have eqn : c + d * (a + f * (r + 3 ^ h * j)) = c + d * a + (d * f) * (r + 3 ^ h * j) := by ring
  rw [eqn]
  exact (all j).2.2

/-- Any prescribed ternary prefix of the complete original admissible master.
Here a may be any representative and the output R is canonical at depth D. -/
theorem master_prefix (a k : ℕ) : ∃ D R, k ≤ D ∧ R < 3 ^ D ∧
    ∀ j, (R + 3 ^ D * j) % 3 ^ k = a % 3 ^ k ∧ Funded (1 + 9 * (R + 3 ^ D * j)) := by
  have thick := affine_row 1 9 (by decide) (by decide) (by intro t; omega)
  let a₀ := a % 3 ^ k
  obtain ⟨h,r,hr,all⟩ := thick a₀ (3 ^ k) (by positivity)
  have small : a₀ < 3 ^ k := Nat.mod_lt _ (by positivity)
  refine ⟨k + h, a₀ + 3 ^ k * r, by omega, ?_, ?_⟩
  · calc
      _ < 3 ^ k + 3 ^ k * r := Nat.add_lt_add_right small _
      _ = 3 ^ k * (r + 1) := by ring
      _ ≤ 3 ^ k * 3 ^ h := Nat.mul_le_mul_left _ hr
      _ = 3 ^ (k + h) := (pow_add _ _ _).symm
  · intro j
    have eqn : (a₀ + 3 ^ k * r) + 3 ^ (k + h) * j = a₀ + 3 ^ k * (r + 3 ^ h * j) := by rw [pow_add]; ring
    rw [eqn]
    exact ⟨by dsimp [a₀]; rw [Nat.add_mul_mod_self_left, Nat.mod_mod], all j⟩

private theorem together {S T : ℕ → Prop} (A : OnRefinements S) (B : OnRefinements T) :
    OnRefinements (fun n => S n ∧ T n) := by
  intro a d pd
  obtain ⟨h,r,hr,one⟩ := A a d pd
  obtain ⟨k,s,hs,two⟩ := B (a + d * r) (d * 3 ^ h) (Nat.mul_pos pd (by positivity))
  refine ⟨h + k, r + 3 ^ h * s, ?_, ?_⟩
  · calc
      _ < 3 ^ h + 3 ^ h * s := Nat.add_lt_add_right hr _
      _ = 3 ^ h * (s + 1) := by ring
      _ ≤ 3 ^ h * 3 ^ k := Nat.mul_le_mul_left _ hs
      _ = 3 ^ (h + k) := (pow_add _ _ _).symm
  · intro j
    constructor
    · rw [show a + d * ((r + 3 ^ h * s) + 3 ^ (h + k) * j) =
          a + d * (r + 3 ^ h * (s + 3 ^ k * j)) by rw [pow_add]; ring]
      exact one (s + 3 ^ k * j)
    · rw [show a + d * ((r + 3 ^ h * s) + 3 ^ (h + k) * j) =
          (a + d * r) + (d * 3 ^ h) * (s + 3 ^ k * j) by rw [pow_add]; ring]
      exact two j

/-- All rows use the SAME local cofactor. Each row supplies Below at its own
buyer, and the family may be chosen before a new initial progression is given. -/
theorem finite_rows (rows : List (ℕ × ℕ))
    (valid : ∀ row ∈ rows, 0 < row.1 ∧ 0 < row.2 ∧ ∀ t, (row.1 + row.2 * t) % 3 ≠ 0) :
    OnRefinements (fun n => ∀ row ∈ rows, Funded (row.1 + row.2 * n)) := by
  induction rows with
  | nil =>
    intro a d pd
    exact ⟨0, 0, by decide, by simp⟩
  | cons row rest ih =>
    obtain ⟨pc,pd,units⟩ := valid row (by simp)
    have children := ih (fun v hv => valid v (List.mem_cons_of_mem _ hv))
    intro a d p
    obtain ⟨h,r,hr,all⟩ := together (affine_row _ _ pc pd units) children a d p
    refine ⟨h, r, hr, ?_⟩
    intro j v hv
    rcases List.mem_cons.mp hv with same | mem
    · subst v; exact (all j).1
    · exact (all j).2 v mem

#print axioms original_payment
#print axioms every_progression
#print axioms master_prefix
#print axioms finite_rows
end CollatzConjecture.Row314UnitMasterRefinement
