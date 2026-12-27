import Collatz.Community.Ledger.Row314SelectedEnvelope
import Collatz.Community.Ledger.Row314BatchQuarterTransport
import Collatz.Community.Ledger.Row314BatchAffordableForest
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314DirectFullLocalization
import Collatz.Community.Ledger.FifthDirectInteriorPay

/-! Selected terminal tests at the buyer. Uses @uimspeedrun's companion-five
graph and forest approach, the published direct-root checks reported in
@thomasholloway's n-6b37fea5f9, and @kelvinleung's proposed fifth-word query
from n-b531d9742b. The last application imports the original FifthDirectInteriorPay
book and is conditional on a certified test for that query. -/

namespace CollatzConjecture.Row314Selected
open Row314GraphModularAvoid (Checks Safe In disjoint disjoint_sound safe)
open Row314CompFiveGraph (book)
open Row314CompFiveLocate (pick)

/-- A smaller certificate interface. A mask at node i need only exclude the
actual selected input rays for i, without excluding all natural parameters. -/
def masksClear (sites : List Site) (bad : ℕ → List Ray) : Bool :=
  sites.all fun p => (bad p.1).all fun q => disjoint p.2.1 p.2.2 q

theorem safe_of_masks {sites : List Site} {bad : ℕ → List Ray}
    (ok : masksClear sites bad = true) {i v : ℕ} (used : Has sites i v) :
    Safe bad i v := by
  obtain ⟨r,member,u,rfl⟩ := used
  intro q hq
  have onSite := List.all_eq_true.mp ok (i,r) member
  exact disjoint_sound (List.all_eq_true.mp onSite q hq) u

/-- Turn a local graph certificate and a check of just the selector
into the exact global Boolean, without kernel-expanding every terminal. -/
theorem separated_of_masks {r : Ray} {bad : ℕ → List Ray}
    (graph : Checks book r bad) (ok : masksClear (plan46 (0,1)) bad = true) :
    separated (envelope (0,1)) r = true := by
  apply (separated_exact r).mpr
  rintro v t ⟨z,picked,used⟩
  have locator : Correct pick plan46 := correct46
  have atSite := (locator (0,1) z.index z.parameter).mpr
    ⟨t,z,by simpa only [atN,Nat.one_mul,Nat.zero_add] using picked,rfl,rfl⟩
  have all : ∀ i n, book.get i = some n →
      Row314GraphModularAvoid.node Row314CompFiveData.header r bad i n = true := by
    intro i n h
    simpa only [Nat.zero_add] using graph i n h
  exact safe all used (safe_of_masks ok atSite) (Nat.add_mul_mod_self_left _ _ _)

#print axioms separated_of_masks
end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314CommonRank (Below Paid parent)
open Row314BatchPointed (weight)
open Row314BatchQuarterTransport (stock)
open Row314BatchAffordableForest (Edge)
open ThreeLowPairRank (Q)
open TriplingRankWall (Uniform)

/-- The stock induction hypothesis is available at every caller on a separated ray. -/
theorem stock_below_on_ray {r : Ray} (ok : separated (envelope (0,1)) r = true) (u : ℕ)
    {P : ℕ → Prop} (below : Below weight P (atN r u)) :
    Below stock P (atN r u) :=
  Row314BatchQuarterTransport.stock_below (unmarked ok u) below

/-- At the Batch scale, an unpromoted Middle caller also keeps its stock budget. -/
theorem middle_below_on_ray {r : Ray} (ok : separated (envelope (0,1)) r = true) (u : ℕ)
    {P : ℕ → Prop} (off : ¬Row314MiddleFootprints.Promoted (atN r u))
    (below : Below weight P (atN r u)) :
    Below (Row314MiddleFootprints.weight ThreeRow224Closed.scale) P (atN r u) := by
  have old := stock_below_on_ray ok u below
  intro c pos phase less
  apply old c pos phase
  have eq : Row314MiddleFootprints.weight ThreeRow224Closed.scale (atN r u) = stock (atN r u) :=
    Row314MiddleRaise.weight_eq off ThreeRow224Closed.scale
  rw [← eq]
  exact (Row314MiddleRaise.weight_le Row314MiddleFootprints.Allowed ThreeRow224Closed.scale c).trans_lt less

theorem stock_paid_on_ray {r : Ray} {h u : ℕ} (ok : separated (envelope (0,1)) r = true)
    (address : atN r u = parent h) (paid : Paid stock h) : Paid weight h :=
  Row314BatchQuarterTransport.stock_paid (address ▸ unmarked ok u) paid

theorem omitted_at_stock_ray {r : Ray} {h u : ℕ} (ok : separated (envelope (0,1)) r = true)
    (address : atN r u = parent h) (pay : Uniform stock (atN r u)) : ¬Edge h :=
  Row314BatchAffordableForest.omitted_at_stock (address ▸ unmarked ok u) (address ▸ pay)

theorem edge_outside_stock_rays {xs : List Ray} {h : ℕ}
    (cert : ∀ r ∈ xs, separated (envelope (0,1)) r = true ∧ ∀ u, Uniform stock (atN r u))
    (edge : Edge h) : ¬Covers xs (parent h) := by
  rintro ⟨r, member, u, address⟩
  obtain ⟨ok, pay⟩ := cert r member
  exact omitted_at_stock_ray ok address (pay u) edge

/-- A collection of whole-ray stock payments can be removed from the forest callback. -/
theorem open_steps_iff_outside_stock_rays {xs : List Ray}
    (cert : ∀ r ∈ xs, separated (envelope (0,1)) r = true ∧ ∀ u, Uniform stock (atN r u)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Edge h → ¬Covers xs (parent h) →
        Below weight ReachesOne (parent h) → Q ReachesOne (parent h) := by
  apply Row314BatchAffordableForest.open_steps_iff.trans
  constructor
  · intro all h edge _ below
    exact all h edge below
  · intro rest h edge below
    exact rest h edge (edge_outside_stock_rays cert edge) below

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected
open Row314CommonRank (Below parent)
open Row314BatchPointed (weight)
open Row314BatchAffordableForest (Edge)
open TriplingRankWall (Uniform)
open ThreeLowPairRank (Q)

noncomputable abbrev Middle := Row314MiddleFootprints.weight ThreeRow224Closed.scale

/-- Every H1 buyer is outside the promoted companion-five phase. -/
theorem h1_middle {q : Ray} (ok : h1Separated q = true) (v : ℕ)
    {P : ℕ → Prop} (below : Below weight P (82+576*atN q v)) :
    Below Middle P (82+576*atN q v) := by
  have off : ¬Row314MiddleFootprints.Promoted (82+576*atN q v) := by
    intro h
    have := h.1
    omega
  rw [← at_push] at off below ⊢
  exact middle_below_on_ray ok v off below

/-- At the actual Batch buyer this removes a family paid by Middle. -/
theorem omit_h1_middle {q : Ray} (ok : h1Separated q = true) {h v : ℕ}
    (addr : parent h = 82+576*atN q v) (paid : Uniform Middle (parent h)) :
    ¬Edge h := by
  apply Row314BatchAffordableForest.omitted
  intro _ P inv below
  apply paid P inv
  rw [addr] at below ⊢
  exact h1_middle ok v below

def Replayed (qs : List Ray) (b : ℕ) : Prop :=
  ∃ q ∈ qs, ∃ v, b = 82+576*atN q v

theorem open_steps_iff_remaining {qs : List Ray}
    (cert : ∀ q ∈ qs, h1Separated q = true ∧ ∀ v, Uniform Middle (82+576*atN q v)) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Edge h → ¬Replayed qs (parent h) →
        Below weight ReachesOne (parent h) → Q ReachesOne (parent h) := by
  apply Row314BatchAffordableForest.open_steps_iff.trans
  constructor
  · intro all h edge _ below
    exact all h edge below
  · intro rest h edge below
    refine rest h edge ?_ below
    rintro ⟨q,mem,v,addr⟩
    obtain ⟨ok,paid⟩ := cert q mem
    exact omit_h1_middle ok addr (by rw [addr]; exact paid v) edge

#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314DirectShieldCrossings (Root)
open Row314DirectCrossedTable (Covered TerminalPhase)
open Row314CommonRank (parent Below)
open Row314BatchPointed (weight)
open Row314BatchAffordableForest (Edge)
open ThreeLowPairRank (Q)

/-- A kernel-friendly route to an exact query on an existing direct root.
Uses the published full direct localization and its checked picker. -/
theorem direct_phase {f : Root} {v : ℕ}
    (hit : possible (envelope (0,1)) (f.buyer v) = true) : TerminalPhase f v := by
  obtain ⟨t,z,hz,used⟩ := (possible_exact _).mp hit
  exact (Row314DirectFullLocalization.classified f v).resolve_right
    (Row314DirectFullAudit.safe used (Row314DirectFullSelected.pick_safe t hz))

def direct (f : Root) (r : Ray) : Ray := push (9*f.seed+1) (9*f.stride) r

theorem direct_at (f : Root) (r : Ray) (v : ℕ) :
    atN (direct f r) v = f.buyer (atN r v) := by
  rw [direct, at_push]
  simp only [Row314DirectShieldCrossings.Root.buyer, Row314DirectShieldCrossings.Root.p,
    Nat.mul_add,Nat.mul_assoc]
  omega

theorem direct_query (f : Root) (r : Ray)
    (ok : ∀ v, ¬TerminalPhase f (atN r v)) :
    separated (envelope (0,1)) (direct f r) = true := by
  apply (separated_iff _ _).mpr
  intro v hit
  rw [direct_at] at hit
  exact ok v (direct_phase ((possible_iff _ _).mpr hit))

theorem entire29 (r : Ray) : separated (envelope (0,1)) (direct .row29 r) = true := by
  apply direct_query
  rintro v ⟨s,mem,_⟩
  exact List.not_mem_nil mem

theorem entire40 (r : Ray) : separated (envelope (0,1)) (direct .row40 r) = true := by
  apply direct_query
  rintro v ⟨s,mem,_⟩
  exact List.not_mem_nil mem

/-- Every entry of any published page gives a true full-ray test,
including at parameters below the first possible primitive value. -/
theorem page_query {f : Root} (page : Row314DirectCrossedTable.Page f)
    {r : ℕ} (mem : r ∈ page.residues) :
    separated (envelope (0,1)) (direct f (r,2^page.bits)) = true := by
  apply direct_query
  rintro v ⟨s,hs,hit⟩
  exact Row314GraphModularAvoid.disjoint_sound
    (List.all_eq_true.mp (List.all_eq_true.mp page.separated r mem) s hs) v hit

/-- The checked selection test can be consumed at the original Batch caller. -/
theorem direct_omitted {f : Root} {v h : ℕ} (hit : Covered f v)
    (addr : parent h = f.buyer v) : ¬Edge h := by
  have off : ¬Row314BatchPointed.Discounted (f.buyer v) :=
    fun mark => Row314DirectCrossedTable.outside hit (direct_phase (discounted_possible mark))
  apply Row314BatchAffordableForest.omitted
  intro _
  rw [addr]
  exact fun _ inv below => Original54CrossedRank.buy inv
    (Row314DirectCrossedTable.batch hit off) below

/-- For a stock-purchasable caller that survives, an actual selected
terminal is compulsory. No decidability of the discount predicate is used. -/
theorem edge_selected {h : ℕ} (edge : Edge h)
    (pay : TriplingRankWall.Uniform Row314BatchQuarterTransport.stock (parent h)) :
    possible (envelope (0,1)) (parent h) = true := by
  cases ans : possible (envelope (0,1)) (parent h) with
  | true => rfl
  | false => exact (Row314BatchAffordableForest.omitted_at_stock (unmarked_point ans) pay edge).elim

def Outstanding (b : ℕ) : Prop :=
  (∀ f v, Covered f v → b ≠ f.buyer v) ∧
  (TriplingRankWall.Uniform Row314BatchQuarterTransport.stock b →
    possible (envelope (0,1)) b = true)

theorem open_steps_iff_outstanding :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ h, Edge h → Outstanding (parent h) →
        Below weight ReachesOne (parent h) → Q ReachesOne (parent h) := by
  apply Row314BatchAffordableForest.open_steps_iff.trans
  constructor
  · intro all h edge _ below
    exact all h edge below
  · intro rest h edge below
    exact rest h edge ⟨fun _ _ hit eq => direct_omitted hit eq edge, edge_selected edge⟩ below

#print axioms entire29
#print axioms page_query
#print axioms open_steps_iff_outstanding
end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314CommonRank (Below)
open Row314BatchPointed (weight)
open ThreeLowPairRank (Q)

/-- The physical fifth-word D progression lies inside this query ray. -/
def fifthRay : Ray := (1728194194, 2038431744)

private theorem fifth_address (t : ℕ) :
    atN fifthRay (106656150054201 + 771220920950784*t) = FifthCarryAxis.d t := by
  unfold atN fifthRay FifthCarryAxis.d
  omega

private theorem fifth_stock_eq :
    FifthUniversalPrice.W (fun _ => False) ThreeRow224Closed.scale = Row314BatchQuarterTransport.stock := by
  funext n
  exact Row314MiddleRaise.weight_eq (fun h => h.2.2.2.2) ThreeRow224Closed.scale

/-- Each published lower-donor purchase is valid under the actual Batch `Below`
    at the same fifth-word caller when the selected-envelope check succeeds. -/
theorem fifth_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ok : separated (envelope (0,1)) fifthRay = true) (i : Fin 18) (u : ℕ)
    (win : (FifthDirectInteriorBook.row i).lowerDonor = true)
    (below : Below weight P (FifthCarryAxis.d (FifthDirectInteriorBook.index i u))) :
    Q P (FifthCarryAxis.d (FifthDirectInteriorBook.index i u)) := by
  let t := FifthDirectInteriorBook.index i u
  have unmarkedD : ¬ Row314BatchPointed.Discounted (FifthCarryAxis.d t) := by
    rw [← fifth_address t]
    exact unmarked ok _
  have stockBelow := Row314BatchQuarterTransport.stock_below unmarkedD below
  rw [← fifth_stock_eq] at stockBelow
  exact FifthDirectInteriorPay.lower_donor inv (fun _ => False) ThreeRow224Closed.scale i u win stockBelow

/-- Row zero uses a fee-one receipt at `b41472_34660[21]`. -/
theorem fifth_pay_row0 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ok : separated (envelope (0,1)) fifthRay = true) (u : ℕ)
    (below : Below weight P (FifthCarryAxis.d (991939+1594323*u))) :
    Q P (FifthCarryAxis.d (991939+1594323*u)) :=
  fifth_pay inv ok 0 u (by decide) below

#print axioms fifth_pay
end CollatzConjecture.Row314Selected
