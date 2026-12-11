import Collatz.Community.Ledger.HeightTwoPopulationMenus
namespace CollatzConjecture.HeightTwoPopulationCount
open Finset
open HeightTwoPopulationGrid (address source slot blocks)
open HeightTwoPopulationTrajectory (limit)
open HeightTwoPopulationMenus (Deleted)
set_option maxRecDepth 1500
set_option maxHeartbeats 2300000

def upper (t : ℕ) := 2^(15*HeightTwoPopulationGrid.grade t+5)
noncomputable def removed (X : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 X).filter fun b=>b%1152=946 ∧ Deleted b

def good := ((List.range 2187).filter HeightTwoLargeBook.accepted).toFinset

theorem good_count : good.card=554 := by
  unfold good
  rw [List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact HeightTwoLargeBook.score

private theorem read {r : ℕ} (h : r∈good) : r<2187 ∧ HeightTwoLargeBook.accepted r=true := by
  change r∈((List.range 2187).filter HeightTwoLargeBook.accepted).toFinset at h
  obtain ⟨bound,ok⟩:=List.mem_filter.mp (List.mem_toFinset.mp h)
  exact ⟨List.mem_range.mp bound,ok⟩

attribute [local irreducible] good

theorem member {t w : ℕ} (hu : 1+9*w ≤ limit (HeightTwoPopulationGrid.grade t)) (ok : HeightTwoLargeBook.accepted (address t w)=true) :
    source t w∈removed (upper t) := by
  classical
  have bounds:=HeightTwoPopulationTrajectory.within (HeightTwoPopulationGrid.grade t) (1+9*w) (by unfold HeightTwoPopulationGrid.grade;omega) (by omega) hu
  have high : 2^780 < source t w := bounds.1
  have last : source t w < upper t := bounds.2.1
  have shape:=HeightTwoPopulationGrid.position t w
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,last⟩,by omega,HeightTwoPopulationMenus.removed hu ok⟩

/-- At all scales, the primary swapped donor already certifies
at least ceil(2^(4k-4)/81) genuinely removed previous menus. -/
theorem primary (t : ℕ) : limit (HeightTwoPopulationGrid.grade t)≤81*(removed (upper t)).card := by
  let n:=(limit (HeightTwoPopulationGrid.grade t)+80)/81
  have inc : (range n).card≤(removed (upper t)).card := by
    apply card_le_card_of_injOn (fun i=>source t (9*i))
    · intro i h
      have sm:=mem_range.mp h
      exact member (by dsimp [n] at sm;omega) (HeightTwoPopulationGrid.primary t i)
    intro i _ j _ e
    have:=HeightTwoPopulationGrid.source_inj t e
    omega
  rw [card_range] at inc
  dsimp [n] at inc;omega

/-- Each complete block of 19683 cofactors contains 554 different
old nonempty menus whose new portfolios are empty, for every t. -/
theorem portfolio (t : ℕ) : 554*(limit (HeightTwoPopulationGrid.grade t)/19683)≤(removed (upper t)).card := by
  let f : ℕ×ℕ→ℕ := fun z=>source t (slot t z.1 z.2)
  have inc : (good ×ˢ range (blocks t)).card≤(removed (upper t)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨r,j⟩ h
      obtain ⟨hr,hj⟩: r∈good ∧ j∈range (blocks t) := mem_product.mp h
      obtain ⟨small,yes⟩:=read hr
      have coord:=HeightTwoPopulationGrid.mod_slot t r j small
      have ok : HeightTwoLargeBook.accepted (address t (slot t r j))=true := by
        rw [←HeightTwoLargeBook.periodic,coord];exact yes
      exact member (HeightTwoPopulationGrid.slot_bound r (mem_range.mp hj)) ok
    rintro ⟨r,i⟩ hr ⟨s,j⟩ hs eq
    have h1 : r∈good ∧ i∈range (blocks t) := mem_product.mp hr
    have h2 : s∈good ∧ j∈range (blocks t) := mem_product.mp hs
    have inj:=HeightTwoPopulationGrid.source_inj t eq
    have pair:=HeightTwoPopulationGrid.slot_injective (read h1.1).1
      (read h2.1).1 inj
    exact Prod.ext pair.1 pair.2
  simpa only [card_product,card_range,good_count,blocks] using inc

/-- An integer power-law statement for the actual callback sets; no
assumption on the unverified residue classes is needed to obtain this bound. -/
theorem power_law (t : ℕ) : (upper t)^4≤2^80*(81*(removed (upper t)).card)^15 := by
  have scale : (upper t)^4=2^80*(limit (HeightTwoPopulationGrid.grade t))^15 := by
    unfold upper limit;rw [←pow_mul,←pow_mul,←pow_add]
    congr 1;unfold HeightTwoPopulationGrid.grade;omega
  rw [scale]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (primary t) 15)

#print axioms good_count
#print axioms member
#print axioms primary
#print axioms portfolio
#print axioms power_law
end CollatzConjecture.HeightTwoPopulationCount
