import Collatz.Community.Ledger.PowerThreadNeighbours
import Collatz.Community.Ledger.ShortcutLabel -- invariant-label lemma: shared home by @uimspeedrun (n-ee4583e2f7)

/-!
# Hub relations on 27 power-window lines

The line `W = ⟨215129980403794, 2^32*3^10⟩` contains anton's line `PowerThreadUnwind.B` as the
sub-line `N = 13 + 27 n` (`sub_line`). Write `b = value W N` and `U = 19405447460387 + 3^28 N`.

* `good`, `address`: `b % 9393093476352 = 8481923924050` and `b % 576 = 82` (`Good W`).
* `iter_value`, `iter_upper`: `T^32 b = 9U - 16` and `T^32 (9b - 1) = U`.
* `hub`: four ternary tokens (`t1 … t4`, receipts `b13824_11442Path[10,11,12]` and
  `b41472_37042Path[0]`, every clock equal on both arms) give, for every shortcut-invariant `P`
  with `Below old P b`, the hub relations
  `P(9U-16) ↔ P(243U-451) ↔ P(3^9U-36602) ↔ P(3U-5)` and `P(9U-16) ↔ P(3^7U-3941)`.
  Each token passes `PowerThreadTernary.Fits W`, so `PowerThreadTernary.charge` prices every helper
  strictly below `b` at the rank `old`.
* `reduce`: under `Below old P b`, `Q P b ↔ (P U ↔ P (3U-5))`.
* `rank_reduce`: the induction step at the current rank,
  `(Below rank P b → Q P b) ↔ (Below old P b → (P U ↔ P (3U-5)))`, through the two rank
  transfers `Row314PrepaidRank.step_iff` and `Row314CertifiedBudgetRank.step_iff`, as in
  `PowerThreadTernary.use_covered`.

The hub relations are stated under `Below old`, the rank at which the tokens are priced (as in
`PowerThreadTernary.literal`); the current `rank` may discount a non-live caller below `old`,
so the transfer to `rank` is given in the induction-step form `rank_reduce`.

Data and replay: Dingus53, note n-7fc648bd12 (work/line-family/hub27.log). Format and tools:
anton's `PowerThreadTernary` and `PowerThreadUnwind`. This proves no open step by itself.
-/

namespace CollatzConjecture.PowerThreadHub27
open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314CommonRank (Below)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (rank)
open PowerThreadTernary (Token joint Fits charge)
open PowerThreadNeighbours (Good)
open AffineHelperChain (Hop)
open ThreeLowPairRank (Q)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 50000
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 500

/-- The line of slope `2^32*3^10`. -/
def W : Form := ⟨215129980403794,253613523861504⟩

/-- The hub parameter `U(N)`. -/
def U (N : ℕ) : ℕ := 19405447460387+3^28*N

/-- The label `m*U - d` as an affine form in `N`. -/
def lab (m d : ℕ) : Form := ⟨m*19405447460387-d,m*3^28⟩

theorem lab_aux (m a s d N : ℕ) (h : d ≤ m*a) : m*a-d+m*s*N = m*(a+s*N)-d := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

theorem lab_value (m d N : ℕ) (h : d ≤ m*19405447460387) :
    value (lab m d) N = m*U N - d := by
  unfold value lab U
  dsimp only
  exact lab_aux m 19405447460387 (3^28) d N h

theorem sub_line (n : ℕ) : value W (13+27*n) = 3512105790603346+6847565144260608*n := by
  unfold value W
  dsimp only
  omega

theorem address (N : ℕ) : value W N%9393093476352=8481923924050 := by
  unfold value W
  dsimp only
  omega

theorem good : Good W := fun t =>
  ⟨by unfold value W;dsimp only;omega,PowerThreadMask.unmarked Extra (address t)⟩

theorem endW : endpoint W 32=lab 9 16 := by decide +kernel
theorem upperW : endpoint (upper W) 32=lab 1 0 := by decide +kernel

theorem iter_value (N : ℕ) : shortcutStep^[32] (value W N)=9*U N-16 := by
  rw [endpoint_value W 32 N (by decide +kernel),endW,lab_value 9 16 N (by norm_num)]

theorem iter_upper (N : ℕ) : shortcutStep^[32] (9*value W N-1)=U N := by
  have e : 9*value W N-1=value (upper W) N := by
    unfold value upper W
    dsimp only
    omega
  rw [e,endpoint_value (upper W) 32 N (by decide +kernel),upperW,lab_value 1 0 N (by norm_num)]
  simp

def t1 : Token :=
  joint .b13824_11442Path 10 (by decide) ⟨10139656847445156335410,11953490159763789447168⟩
    true 67 (by decide +kernel)
def t2 : Token :=
  joint .b13824_11442Path 11 (by decide) ⟨3379885615815052112434,3984496719921263149056⟩
    false 67 (by decide +kernel)
def t3 : Token :=
  joint .b13824_11442Path 12 (by decide) ⟨281657134651254342706,332041393326771929088⟩
    true 65 (by decide +kernel)
def t4 : Token :=
  joint .b41472_37042Path 0 (by decide) ⟨81117254779561491812146,95627921278110315577344⟩
    true 70 (by decide +kernel)

theorem valid1 : t1.hop.Valid := by decide +kernel
theorem valid2 : t2.hop.Valid := by decide +kernel
theorem valid3 : t3.hop.Valid := by decide +kernel
theorem valid4 : t4.hop.Valid := by decide +kernel
theorem fits1 : Fits W t1 := by decide +kernel
theorem fits2 : Fits W t2 := by decide +kernel
theorem fits3 : Fits W t3 := by decide +kernel
theorem fits4 : Fits W t4 := by decide +kernel
theorem entry1 : t1.hop.entry=lab 9 16 := by decide +kernel
theorem exit1 : t1.hop.exit=lab 243 451 := by decide +kernel
theorem entry2 : t2.hop.entry=lab 243 451 := by decide +kernel
theorem exit2 : t2.hop.exit=lab (3^9) 36602 := by decide +kernel
theorem entry3 : t3.hop.entry=lab (3^9) 36602 := by decide +kernel
theorem exit3 : t3.hop.exit=lab 3 5 := by decide +kernel
theorem entry4 : t4.hop.entry=lab 9 16 := by decide +kernel
theorem exit4 : t4.hop.exit=lab (3^7) 3941 := by decide +kernel

theorem iter_iff {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    ∀ j x, P x ↔ P (shortcutStep^[j] x)
  | 0, _ => Iff.rfl
  | j+1, x => shortcutLabel_iterate inv (j+1) x

/-- One priced token transfers the comparison across its helper. -/
theorem helper {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) {r : Token}
    (ok : r.hop.Valid) (fit : Fits W r) (N : ℕ) (below : Below old P (value W N)) :
    P (value r.hop.entry N) ↔ P (value r.hop.exit N) := by
  obtain ⟨p,m,w⟩ := charge ok fit (good N).1 (good N).2
  exact Hop.sound inv ok N (below _ p m w)

/-- **The four hub relations** on the 27 power-window lines. -/
theorem hub {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (N : ℕ)
    (below : Below old P (value W N)) :
    (P (9*U N-16) ↔ P (243*U N-451)) ∧ (P (243*U N-451) ↔ P (3^9*U N-36602)) ∧
    (P (3^9*U N-36602) ↔ P (3*U N-5)) ∧ (P (9*U N-16) ↔ P (3^7*U N-3941)) := by
  have h1 := helper inv valid1 fits1 N below
  have h2 := helper inv valid2 fits2 N below
  have h3 := helper inv valid3 fits3 N below
  have h4 := helper inv valid4 fits4 N below
  rw [entry1,exit1,lab_value 9 16 N (by norm_num),lab_value 243 451 N (by norm_num)] at h1
  rw [entry2,exit2,lab_value 243 451 N (by norm_num),lab_value (3^9) 36602 N (by norm_num)] at h2
  rw [entry3,exit3,lab_value (3^9) 36602 N (by norm_num),lab_value 3 5 N (by norm_num)] at h3
  rw [entry4,exit4,lab_value 9 16 N (by norm_num),lab_value (3^7) 3941 N (by norm_num)] at h4
  exact ⟨h1,h2,h3,h4⟩

/-- Under `Below old`, the comparison at `b` reduces to `P U ↔ P (3U-5)`. -/
theorem reduce {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (N : ℕ)
    (below : Below old P (value W N)) :
    Q P (value W N) ↔ (P (U N) ↔ P (3*U N-5)) := by
  obtain ⟨h1,h2,h3,-⟩ := hub inv N below
  have lo : P (value W N) ↔ P (9*U N-16) := (iter_iff inv 32 _).trans (by rw [iter_value])
  have hi : P (9*value W N-1) ↔ P (U N) := (iter_iff inv 32 _).trans (by rw [iter_upper])
  have chain := h1.trans (h2.trans h3)
  show (P (value W N) ↔ P (9*value W N-1)) ↔ _
  rw [propext lo,propext hi,propext chain]
  exact Iff.comm

theorem step_iff {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (b : ℕ) :
    (Below rank P b → Q P b) ↔ (Below old P b → Q P b) :=
  ((Row314PrepaidRank.step_iff (W:=old) inv b).trans
    (Row314CertifiedBudgetRank.step_iff (W:=Row314ExternalBudget.previous)
      (M:=fun c => ¬Row314ResidualBuyerRank.Live c) inv b)).symm

/-- **The induction step at the current rank** on the 27 lines. -/
theorem rank_reduce {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) (N : ℕ) :
    (Below rank P (value W N) → Q P (value W N)) ↔
      (Below old P (value W N) → (P (U N) ↔ P (3*U N-5))) := by
  rw [step_iff inv]
  exact ⟨fun f b => (reduce inv N b).mp (f b),fun f b => (reduce inv N b).mpr (f b)⟩

#print axioms lab_value
#print axioms sub_line
#print axioms address
#print axioms good
#print axioms iter_value
#print axioms iter_upper
#print axioms helper
#print axioms hub
#print axioms reduce
#print axioms step_iff
#print axioms rank_reduce
end CollatzConjecture.PowerThreadHub27
