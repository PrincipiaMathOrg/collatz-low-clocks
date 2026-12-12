import Collatz.Community.Ledger.HeightTwoDyadic625Book
import Collatz.Community.Ledger.HeightTwoChainKernel

/-! # A 22-leaf dyadic book closing `q ≡ 573 (mod 2187)` at row-314 height two

The 22 leaves of findings n-9425d3d771 §1 (periods `2187 · 2^m`, `2 ≤ m ≤ 10`) partition the
whole ternary class `q ≡ 573 (mod 2187)` of the literal row-314 height-two caller
`HeightTwoLiteralPrice.parent q = 946 + 1152 q`. Each leaf is a `HeightTwoChainKernel` chain, so
`HeightTwoChainKernel.pay` buys `Q P (parent q)` for every such `q` at the original price. The
frontier of `HeightTwoDyadic625Book` is extended by one more root check; the extended frontier
is empty on this ternary row and is contained in the previous one.
-/

namespace CollatzConjecture.HeightTwoDyadic573Book
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Leaf value)
open HeightTwoChainKernel (valid source source_at)

set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

def book : List Leaf := [
  ⟨573, 34992, 11, [⟨⟨2785627, 169869312⟩, 21, false⟩, ⟨⟨165259, 10077696⟩, 9, false⟩, ⟨⟨37605835, 2293235712⟩, 20, false⟩, ⟨⟨8356852, 509607936⟩, 21, true⟩]⟩,
  ⟨18069, 34992, 11, [⟨⟨935683003, 1811939328⟩, 26, true⟩]⟩,
  ⟨9321, 69984, 12, [⟨⟨482698171, 3623878656⟩, 27, true⟩]⟩,
  ⟨44313, 69984, 12, [⟨⟨12762379, 20155392⟩, 10, false⟩, ⟨⟨258438196, 408146688⟩, 8, false⟩, ⟨⟨645366772, 1019215872⟩, 22, true⟩]⟩,
  ⟨26817, 139968, 13, [⟨⟨130187611, 679477248⟩, 23, false⟩, ⟨⟨7723531, 40310784⟩, 11, false⟩, ⟨⟨156401524, 816293376⟩, 9, false⟩, ⟨⟨390562804, 2038431744⟩, 23, true⟩]⟩,
  ⟨96801, 139968, 13, [⟨⟨5012546491, 7247757312⟩, 28, true⟩]⟩,
  ⟨61809, 279936, 14, [⟨⟨300056923, 1358954496⟩, 24, false⟩, ⟨⟨17801227, 80621568⟩, 12, false⟩, ⟨⟨360474868, 1632586752⟩, 10, false⟩, ⟨⟨900170740, 4076863488⟩, 24, true⟩]⟩,
  ⟨201777, 279936, 14, [⟨⟨10448364475, 14495514624⟩, 29, true⟩]⟩,
  ⟨131793, 1119744, 16, [⟨⟨6824485819, 57982058496⟩, 31, true⟩]⟩,
  ⟨691665, 1119744, 16, [⟨⟨3357704539, 5435817984⟩, 26, false⟩, ⟨⟨199199755, 322486272⟩, 14, false⟩, ⟨⟨4033795060, 6530347008⟩, 12, false⟩, ⟨⟨10073113588, 16307453952⟩, 26, true⟩]⟩,
  ⟨411729, 1119744, 16, [⟨⟨1998750043, 5435817984⟩, 26, false⟩, ⟨⟨118578187, 322486272⟩, 14, false⟩, ⟨⟨25612888699, 69657034752⟩, 17, false⟩, ⟨⟨68301036532, 185752092672⟩, 20, true⟩, ⟨⟨5330000107, 14495514624⟩, 29, true⟩]⟩,
  ⟨971601, 2239488, 17, [⟨⟨4716659035, 10871635968⟩, 27, false⟩, ⟨⟨12577757131, 28991029248⟩, 30, false⟩, ⟨⟨14149976779, 32614907904⟩, 27, true⟩, ⟨⟨2518391899, 5804752896⟩, 15, true⟩, ⟨⟨50311029259, 115964116992⟩, 32, true⟩, ⟨⟨76496154571, 176319369216⟩, 12, false⟩, ⟨⟨12577757419, 28991029248⟩, 30, true⟩]⟩,
  ⟨2091345, 2239488, 17, [⟨⟨60914862091, 65229815808⟩, 28, false⟩, ⟨⟨164655839179, 176319369216⟩, 12, false⟩, ⟨⟨27073272043, 28991029248⟩, 30, true⟩]⟩,
  ⟨271761, 559872, 15, [⟨⟨14072243131, 28991029248⟩, 30, true⟩]⟩,
  ⟨551697, 559872, 15, [⟨⟨2678227291, 2717908992⟩, 25, false⟩, ⟨⟨158888971, 161243136⟩, 13, false⟩, ⟨⟨3217501684, 3265173504⟩, 11, false⟩, ⟨⟨8034681844, 8153726976⟩, 25, true⟩]⟩,
  ⟨4947, 17496, 10, [⟨⟨144115723, 509607936⟩, 21, false⟩, ⟨⟨1024822900, 3623878656⟩, 27, false⟩, ⟨⟨384308587, 1358954496⟩, 24, true⟩]⟩,
  ⟨13695, 17496, 10, [⟨⟨709190587, 905969664⟩, 25, true⟩]⟩,
  ⟨2760, 17496, 10, [⟨⟨95306356, 603979776⟩, 26, false⟩, ⟨⟨428878603, 2717908992⟩, 25, false⟩, ⟨⟨35739883, 226492416⟩, 23, true⟩]⟩,
  ⟨11508, 69984, 12, [⟨⟨99323956, 603979776⟩, 26, false⟩, ⟨⟨47140084, 286654464⟩, 17, true⟩, ⟨⟨83804635, 509607936⟩, 21, true⟩, ⟨⟨3314539, 20155392⟩, 10, true⟩]⟩,
  ⟨46500, 69984, 12, [⟨⟨1015825483, 1528823808⟩, 21, false⟩, ⟨⟨1605255067, 2415919104⟩, 28, true⟩, ⟨⟨1203941323, 1811939328⟩, 26, true⟩, ⟨⟨300985579, 452984832⟩, 24, true⟩, ⟨⟨126978292, 191102976⟩, 18, true⟩, ⟨⟨200657035, 301989888⟩, 25, true⟩, ⟨⟨126978283, 191102976⟩, 18, true⟩, ⟨⟨4815766900, 7247757312⟩, 28, false⟩, ⟨⟨1830551131, 2754990144⟩, 6, false⟩, ⟨⟨10285236532, 15479341056⟩, 18, true⟩, ⟨⟨13392235, 20155392⟩, 10, true⟩]⟩,
  ⟨29004, 34992, 11, [⟨⟨140804443, 169869312⟩, 21, false⟩]⟩,
  ⟨7134, 8748, 9, [⟨⟨369451963, 452984832⟩, 24, true⟩]⟩
]

theorem checked :
    book.all (fun l => decide (valid l) && decide (l.period ∣ 2239488)) = true := by
  decide +kernel

theorem checked_leaf {l : Leaf} (mem : l ∈ book) : valid l ∧ l.period ∣ 2239488 := by
  have h := List.all_eq_true.mp checked _ mem
  obtain ⟨v, d⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true v, of_decide_eq_true d⟩

def accepts (q : ℕ) : Bool := book.any fun l => q % l.period == l.seed

theorem periodic (q : ℕ) : accepts (q % 2239488) = accepts q := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    obtain ⟨l, mem, e⟩ := List.any_eq_true.mp hit
    apply List.any_eq_true.mpr
    exact ⟨l, mem, by simpa only [Nat.mod_mod_of_dvd _ (checked_leaf mem).2] using e⟩
  intro hit
  obtain ⟨l, mem, e⟩ := List.any_eq_true.mp hit
  apply List.any_eq_true.mpr
  exact ⟨l, mem, by simpa only [Nat.mod_mod_of_dvd _ (checked_leaf mem).2] using e⟩

private theorem table : ∀ t < 1024, accepts (573 + 2187 * t) = true := by
  decide +kernel

theorem accepts_all (q : ℕ) (phase : q % 2187 = 573) : accepts q = true := by
  rw [← periodic q]
  have h1 : q % 2239488 = 573 + 2187 * ((q % 2239488) / 2187) := by omega
  have h2 : (q % 2239488) / 2187 < 1024 := by omega
  rw [h1]
  exact table _ h2

def covered (b : ℕ) : Bool := decide (b % 1152 = 946) && accepts (b / 1152)

theorem covered_parent (q : ℕ) : covered (HeightTwoLiteralPrice.parent q) = accepts q := by
  unfold covered HeightTwoLiteralPrice.parent
  have rem : (946 + 1152 * q) % 1152 = 946 := by omega
  have quo : (946 + 1152 * q) / 1152 = q := by omega
  simp only [rem, quo, decide_true, Bool.true_and]

private theorem pay573 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hit : covered b = true) : Q P b := by
  obtain ⟨physical, hit⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨l, mem, e⟩ := List.any_eq_true.mp hit
  have rem : b % 1152 = 946 := of_decide_eq_true physical
  have phase : (b / 1152) % l.period = l.seed := beq_iff_eq.mp e
  let i := (b / 1152) / l.period
  have addr : b = value (source l) i := by
    rw [source_at]
    have h := Nat.mod_add_div (b / 1152) l.period
    rw [phase] at h
    change l.seed + l.period * i = b / 1152 at h
    rw [h]
    unfold HeightTwoLiteralPrice.parent
    omega
  rw [addr] at below ⊢
  exact HeightTwoChainKernel.pay (checked_leaf mem).1 i inv below

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q : ℕ}
    (phase : q % 2187 = 573)
    (below : TriplingAgreementBelowWith W P (HeightTwoLiteralPrice.parent q)) :
    Q P (HeightTwoLiteralPrice.parent q) :=
  pay573 inv below (by rw [covered_parent]; exact accepts_all q phase)

private theorem pay625 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hit : HeightTwoDyadic625Book.covered b = true) :
    Q P b := by
  unfold HeightTwoDyadic625Book.covered HeightTwoDyadic625Book.accepts at hit
  obtain ⟨physical, hit⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨l, mem, e⟩ := List.any_eq_true.mp hit
  have rem : b % 1152 = 946 := of_decide_eq_true physical
  have phase : (b / 1152) % l.period = l.seed := of_decide_eq_true e
  let i := (b / 1152) / l.period
  have addr : b = value (source l) i := by
    rw [source_at]
    have h := Nat.mod_add_div (b / 1152) l.period
    rw [phase] at h
    change l.seed + l.period * i = b / 1152 at h
    rw [h]
    unfold HeightTwoLiteralPrice.parent
    omega
  rw [addr] at below ⊢
  exact HeightTwoChainKernel.pay (HeightTwoDyadic625Book.checked_leaf mem).1 i inv below

def root (b : ℕ) := covered b || HeightTwoDyadic625Book.root b
def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

private theorem root_eq : root = fun x =>
    (covered x || (HeightTwoDyadic625Book.covered x || HeightTwoWideFrontier.extra x)) ||
      HeightTwoLargeFrontier.root x := by
  funext x
  simp only [root, HeightTwoDyadic625Book.root, HeightTwoWideFrontier.root, Bool.or_assoc]

/-- The added root check works with any funded callback menu at this rank. -/
theorem extend {F : IndependentParentFrontier.Menu} (funded : IndependentParentFrontier.Refines
    ScaledResidualRecursion.frontier F) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d ∈ BoundedRepresentativePurchase.guarded root F ReverseTypedFrontier.size b, Q P d) := by
  rw [root_eq]
  exact HeightTwoLargeFrontier.extend funded inv
    (fun x => covered x || (HeightTwoDyadic625Book.covered x || HeightTwoWideFrontier.extra x))
    fun _ _ below h => (Bool.or_eq_true_iff.mp h).elim (pay573 inv below)
      (fun h1 => (Bool.or_eq_true_iff.mp h1).elim
        (pay625 inv below)
        (fun h2 => (Bool.or_eq_true_iff.mp h2).elim (HeightTwoWideBook.pay inv below)
          (HeightTwoChainBook.pay inv below)))

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ frontier b, Q P d) :=
  extend (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
    (MixedSecondGuardedCriterion.refines _)) inv

theorem row573_empty (q : ℕ) (phase : q % 2187 = 573) :
    frontier (HeightTwoLiteralPrice.parent q) = ∅ := by
  simp [frontier, BoundedRepresentativePurchase.guarded, root, covered_parent,
    accepts_all q phase]

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoDyadic625Book.frontier b := by
  cases h : covered b <;>
    simp [frontier, HeightTwoDyadic625Book.frontier, BoundedRepresentativePurchase.guarded,
      root, h]

#print axioms checked
#print axioms accepts_all
#print axioms pay
#print axioms criterion
#print axioms row573_empty
#print axioms subset
end CollatzConjecture.HeightTwoDyadic573Book
