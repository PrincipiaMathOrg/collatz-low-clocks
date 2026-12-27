import Collatz.Community.Ledger.HeightTwoWideFrontier

/-! # A 19-leaf dyadic book closing `q ≡ 625 (mod 2187)` at row-314 height two

The 19 leaves of findings n-9431627d35 (periods `2187 · 2^m`, `m = 1..9`) partition the whole
ternary class `q ≡ 625 (mod 2187)` of the literal row-314 height-two caller
`HeightTwoLiteralPrice.parent q = 946 + 1152 q`. Each leaf is a `HeightTwoChainKernel` chain,
so `HeightTwoChainKernel.pay` buys `Q P (parent q)` for every such `q` at the original price.
The extended frontier is empty on this whole ternary row and is contained in
`HeightTwoWideFrontier.frontier`.
-/

namespace CollatzConjecture.HeightTwoDyadic625Book
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Leaf value)
open HeightTwoChainKernel (valid source source_at)

set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

def book : List Leaf := [
  ⟨625, 8748, 9, [⟨⟨18228340, 254803968⟩, 20, false⟩, ⟨⟨82027531, 1146617856⟩, 19, true⟩, ⟨⟨36456715, 509607936⟩, 21, true⟩]⟩,
  ⟨4999, 559872, 15, [⟨⟨97086907, 10871635968⟩, 27, false⟩, ⟨⟨81917083, 9172942848⟩, 22, true⟩]⟩,
  ⟨284935, 559872, 15, [⟨⟨5532904891, 10871635968⟩, 27, false⟩, ⟨⟨19672550731, 38654705664⟩, 32, true⟩, ⟨⟨29508826123, 57982058496⟩, 31, false⟩, ⟨⟨4668388507, 9172942848⟩, 22, true⟩]⟩,
  ⟨144967, 1119744, 16, [⟨⟨2814995899, 21743271936⟩, 28, false⟩, ⟨⟨2375152795, 18345885696⟩, 23, true⟩]⟩,
  ⟨704839, 1119744, 16, [⟨⟨13686631867, 21743271936⟩, 28, false⟩, ⟨⟨48663579979, 77309411328⟩, 33, true⟩, ⟨⟨72995369995, 115964116992⟩, 32, false⟩, ⟨⟨11548095643, 18345885696⟩, 23, true⟩]⟩,
  ⟨424903, 559872, 15, [⟨⟨122372299, 161243136⟩, 13, false⟩]⟩,
  ⟨74983, 279936, 14, [⟨⟨21595339, 80621568⟩, 12, false⟩]⟩,
  ⟨214951, 279936, 14, [⟨⟨4173950395, 5435817984⟩, 26, false⟩, ⟨⟨14840712523, 19327352832⟩, 31, true⟩, ⟨⟨22261068811, 28991029248⟩, 30, false⟩, ⟨⟨11885975947, 15479341056⟩, 18, false⟩]⟩,
  ⟨39991, 69984, 12, [⟨⟨776564155, 1358954496⟩, 24, false⟩]⟩,
  ⟨22495, 139968, 13, [⟨⟨436825531, 2717908992⟩, 25, false⟩, ⟨⟨1553157451, 9663676416⟩, 30, true⟩, ⟨⟨1965714868, 12230590464⟩, 24, false⟩, ⟨⟨2798840116, 17414258688⟩, 15, true⟩]⟩,
  ⟨92479, 139968, 13, [⟨⟨1795780027, 2717908992⟩, 25, false⟩]⟩,
  ⟨57487, 279936, 14, [⟨⟨209306827, 1019215872⟩, 22, true⟩, ⟨⟨2511681355, 12230590464⟩, 24, false⟩, ⟨⟨2825641396, 13759414272⟩, 21, false⟩, ⟨⟨7152404788, 34828517376⟩, 16, true⟩]⟩,
  ⟨197455, 559872, 15, [⟨⟨3834211771, 10871635968⟩, 27, false⟩]⟩,
  ⟨477391, 559872, 15, [⟨⟨772502491, 905969664⟩, 25, true⟩, ⟨⟨869065291, 1019215872⟩, 22, false⟩, ⟨⟨15643175275, 18345885696⟩, 23, false⟩, ⟨⟨41715133876, 48922361856⟩, 26, false⟩, ⟨⟨59395180852, 69657034752⟩, 17, true⟩]⟩,
  ⟨127471, 559872, 15, [⟨⟨36711883, 161243136⟩, 13, false⟩, ⟨⟨928221499, 4076863488⟩, 24, false⟩, ⟨⟨6265494964, 27518828544⟩, 22, false⟩, ⟨⟨15859534132, 69657034752⟩, 17, true⟩]⟩,
  ⟨407407, 559872, 15, [⟨⟨117333451, 161243136⟩, 13, false⟩, ⟨⟨2966653243, 4076863488⟩, 24, false⟩, ⟨⟨22528022923, 30958682112⟩, 19, true⟩]⟩,
  ⟨267439, 279936, 14, [⟨⟨5193166267, 5435817984⟩, 26, false⟩]⟩,
  ⟨13747, 17496, 10, [⟨⟨400434292, 509607936⟩, 21, false⟩, ⟨⟨1801954315, 2293235712⟩, 20, true⟩]⟩,
  ⟨2812, 4374, 8, [⟨⟨388405819, 603979776⟩, 26, false⟩, ⟨⟨163858699, 254803968⟩, 20, true⟩]⟩
]

theorem checked : book.all (fun l => decide (valid l ∧ l.period ∣ 1119744)) = true := by
  decide +kernel

theorem checked_leaf {l : Leaf} (mem : l ∈ book) : valid l ∧ l.period ∣ 1119744 :=
  of_decide_eq_true (List.all_eq_true.mp checked _ mem)

def accepts (q : ℕ) : Bool := book.any fun l => decide (q % l.period = l.seed)

theorem periodic (q : ℕ) : accepts (q % 1119744) = accepts q := by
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

private theorem table : ∀ t < 512, accepts (625 + 2187 * t) = true := by
  decide +kernel

theorem accepts_all (q : ℕ) (phase : q % 2187 = 625) : accepts q = true := by
  rw [← periodic q]
  have h1 : q % 1119744 = 625 + 2187 * ((q % 1119744) / 2187) := by omega
  have h2 : (q % 1119744) / 2187 < 512 := by omega
  rw [h1]
  exact table _ h2

def covered (b : ℕ) : Bool := decide (b % 1152 = 946) && accepts (b / 1152)

theorem covered_parent (q : ℕ) : covered (HeightTwoLiteralPrice.parent q) = accepts q := by
  unfold covered HeightTwoLiteralPrice.parent
  have rem : (946 + 1152 * q) % 1152 = 946 := by omega
  have quo : (946 + 1152 * q) / 1152 = q := by omega
  simp only [rem, quo, decide_true, Bool.true_and]

private theorem pay_covered {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith W P b) (hit : covered b = true) : Q P b := by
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
  exact HeightTwoChainKernel.pay (checked_leaf mem).1 i inv below

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q : ℕ}
    (phase : q % 2187 = 625)
    (below : TriplingAgreementBelowWith W P (HeightTwoLiteralPrice.parent q)) :
    Q P (HeightTwoLiteralPrice.parent q) :=
  pay_covered inv below (by rw [covered_parent]; exact accepts_all q phase)

def root (b : ℕ) := covered b || HeightTwoWideFrontier.root b
def frontier := BoundedRepresentativePurchase.guarded root HeightTwoChainWall.callbacks
  ReverseTypedFrontier.size

private theorem root_eq : root = fun x =>
    (covered x || HeightTwoWideFrontier.extra x) || HeightTwoLargeFrontier.root x := by
  funext x
  simp only [root, HeightTwoWideFrontier.root, Bool.or_assoc]

/-- The added root check works with any funded callback menu at this rank. -/
theorem extend {F : IndependentParentFrontier.Menu} (funded : IndependentParentFrontier.Refines
    ScaledResidualRecursion.frontier F) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d ∈ BoundedRepresentativePurchase.guarded root F ReverseTypedFrontier.size b, Q P d) := by
  rw [root_eq]
  exact HeightTwoLargeFrontier.extend funded inv
    (fun x => covered x || HeightTwoWideFrontier.extra x)
    fun _ _ below h => (Bool.or_eq_true_iff.mp h).elim (pay_covered inv below)
      (fun h2 => (Bool.or_eq_true_iff.mp h2).elim (HeightTwoWideBook.pay inv below)
        (HeightTwoChainBook.pay inv below))

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d ∈ frontier b, Q P d) :=
  extend (IndependentParentFrontier.trans MixedCurrentParentUnion.receipts
    (MixedSecondGuardedCriterion.refines _)) inv

theorem row625_empty (q : ℕ) (phase : q % 2187 = 625) :
    frontier (HeightTwoLiteralPrice.parent q) = ∅ := by
  simp [frontier, BoundedRepresentativePurchase.guarded, root, covered_parent,
    accepts_all q phase]

theorem subset (b : ℕ) : frontier b ⊆ HeightTwoWideFrontier.frontier b := by
  cases h : covered b <;>
    simp [frontier, HeightTwoWideFrontier.frontier, BoundedRepresentativePurchase.guarded,
      root, h]

#print axioms checked
#print axioms accepts_all
#print axioms pay
#print axioms criterion
#print axioms row625_empty
#print axioms subset
end CollatzConjecture.HeightTwoDyadic625Book
