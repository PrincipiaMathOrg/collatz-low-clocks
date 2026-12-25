import Collatz.Community.Ledger.MixedAffineSourceRule
import Collatz.Community.Ledger.OneFamilySparseIndexedCore

/-! A shortened paper word gives descent at its own affine source using the
    comparisons bought by its retained prefix. -/
namespace CollatzConjecture.DirectedPrefixSourceRule

open TriplingOneFamilySparseRequests

structure Cut where
  base : Nat
  stride : Nat
  word : Nat
  purchased : List (Nat × Nat)
  omitted : List (Nat × Nat)

def request (c : Cut) (p : Nat × Nat) : RequestRay := ⟨c.base,c.stride,p.1,p.2⟩
def prefixRays (c : Cut) : List RequestRay := c.purchased.map (request c)
def omittedRays (c : Cut) : List RequestRay := c.omitted.map (request c)

private def table (c : Cut) : OneFamilySparseIndexedChecker.RequestTable := fun i =>
  ((prefixRays c).map OneFamilyPaperSourceAdapter.toReq)[i]?

private def run (c : Cut) :=
  OneFamilySparseIndexedChecker.word 0 (table c) c.base c.stride 1 (c.word.size+1)
    c.word c.base c.stride 0

def valid (c : Cut) : Bool :=
  match run c with
  | none => false
  | some o => decide (0 < o.1 ∧ o.1 < c.base ∧ o.2.1 ≤ c.stride ∧ o.2.2 = c.purchased.length)

/-- The numerical word result supplies a smaller representative for every cofactor. -/
theorem cut_descent {c : Cut} (checked : valid c = true) {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : Nat)
    (gates : ∀ r ∈ prefixRays c, ∀ j, source r j = c.base+c.stride*t → Q P (parent r j)) :
    ∃ y, 0 < y ∧ y < c.base+c.stride*t ∧ (P (c.base+c.stride*t) ↔ P y) := by
  cases hw : run c with
  | none => simp [valid,hw] at checked
  | some o =>
    have stop : 0 < o.1 ∧ o.1 < c.base ∧ o.2.1 ≤ c.stride ∧ o.2.2 = c.purchased.length := by
      simpa only [valid,hw,decide_eq_true_eq] using checked
    have calls : OneFamilySparseIndexedChecker.Calls P (table c) (c.base+c.stride*t) := by
      intro i q hq j eq
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hq)
      exact gates r mem j eq
    have label := OneFamilySparseIndexedChecker.word_sound (OneFamilyReduction.laws_of_invariant hp)
      (c.word.size+1) c.word c.base c.stride 0 o hw t calls
    exact ⟨o.1+o.2.1*t, stop.1.trans_le (Nat.le_add_right ..),
      Nat.add_lt_add_of_lt_of_le stop.2.1 (Nat.mul_le_mul_right t stop.2.2.1), label⟩

def erased (cuts : List Cut) (r : RequestRay) : Bool :=
  cuts.any (fun c => (omittedRays c).contains r)

def trimmed (cuts : List Cut) (raw : List RequestRay) : List RequestRay :=
  raw.filter (fun r => !(erased cuts r))

/-- At an affected affine source, use its shortened descent word. At every
    other source, the original source rule has all its requested comparisons. -/
theorem trimmed_rule {cuts : List Cut} {raw : List RequestRay} (rule : SourceRule raw)
    (checked : cuts.all valid = true)
    (prefix_kept : ∀ c ∈ cuts, ∀ r ∈ prefixRays c, r ∈ trimmed cuts raw) :
    SourceRule (trimmed cuts raw) := by
  classical
  intro P hp n hn gates
  by_cases affected : ∃ c ∈ cuts, ∃ t, c.base+c.stride*t=n
  · obtain ⟨c,mem,t,rfl⟩ := affected
    exact cut_descent (List.all_eq_true.mp checked c mem) hp t
      (fun r used => gates r (prefix_kept c mem r used))
  · apply rule P hp n hn
    intro r mem t hit
    cases erased_eq : erased cuts r with
    | false => exact gates r (List.mem_filter.mpr ⟨mem,by simp [erased_eq]⟩) t hit
    | true =>
      obtain ⟨c,mc,contains⟩ := List.any_eq_true.mp erased_eq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp contains)
      exact False.elim (affected ⟨c,mc,t,hit⟩)

/-- The 26 changed source words with an omission beyond the mixed two-arm filter.
    Each ten-bit token is one of the published checker's eight primitive letters. -/
def catalog : List Cut := [
  ⟨912219,497664,0x1004004010040100c01004010040100c030040300401004030040100c030040301002010070100701002010020100701c04008080200800403004030040300c0100c03004030140201c0701c0400804010020100401c0100c03,
    [(276774058,150994944)], [(553548106,301989888), (1539370,839808)]⟩,
  ⟨663387,497664,0x1004004010040100c01004010040100c030040300401004030040100c030040301002010070100701002010020100701c04008080200800403004030040300c0100c03004030140201c0701c0400804010020100401c0100c03,
    [(201276586,150994944)], [(402553162,301989888), (1119466,839808)]⟩,
  ⟨961563,497664,0x400401004010040100c01008070040300403004030040300c0300c0300c080200101804008040100201002010070100701c070100401c0100c0300c0300c0100c03,
    [(145872874,75497472)], [(87622570,45349632), (184620394,95551488)]⟩,
  ⟨611355,497664,0x10010040100401004030040201c0100c0100c0100c0100c0300c0300c08020010180400804010020100201004008070100201c0701c0100c0300c0300c0100c03,
    [(139117546,113246208)], [(55709866,45349632), (117380458,95551488)]⟩,
  ⟨943131,497664,0x10010040100401004030040201c0100c0100c0100c0100c0300c0300c08020010180400804010020100201004008070100201c0701c0100c0300c0300c0100c03,
    [(214615018,113246208)], [(85942954,45349632), (181081450,95551488)]⟩,
  ⟨727743,497664,0x4010010040100401004030040201c010040100c030040100c0100401004010040300c0100c05008040080200804008020080200807,
    [(662408074,452984832)], [(132631210,90699264), (248403034,169869312), (745209226,509607936)]⟩,
  ⟨893631,497664,0x4010010040100401004030040201c010040100c030040100c0100401004010040300c0100c05008040080200804008020080200807,
    [(813403018,452984832)], [(162864298,90699264), (305026138,169869312), (915078538,509607936)]⟩,
  ⟨644799,497664,0x4010010040100401004030040201c010040100c030040100c0100401004010040300c0100c05008040080200804008020080200807,
    [(586910602,452984832)], [(117514666,90699264), (220091482,169869312), (660274570,509607936)]⟩,
  ⟨976575,497664,0x4010010040100401004030040201c010040100c030040100c0100401004010040300c0100c05008040080200804008020080200807,
    [(888900490,452984832)], [(177980842,90699264), (333337690,169869312), (1000013194,509607936)]⟩,
  ⟨853999,497664,0x40040100c0100c030040300403004030040100c0100401004030040201002008020080700403004010040100401004030040601002010040080401002010020080401002010030040301402010020080201002008020080300c0100c0300c03,
    [(553392010,322486272), (1036439722,603979776)], [(388664938,226492416), (61488010,35831808)]⟩,
  ⟨605167,497664,0x40040100c0100c030040300403004030040100c0100401004030040201002008020080700403004010040100401004030040601002010040080401002010020080401002010030040301402010020080201002008020080300c0100c0300c03,
    [(392148874,322486272), (734449834,603979776)], [(275418730,226492416), (43572106,35831808)]⟩,
  ⟨1463067,995328,0x10040100401002010010040300c0300c0300c03004030040100c010040100401004010040100c01008040080200802008020080200807,
    [], [(3995148970,2717908992), (10112720842,6879707136), (1997574490,1358954496)]⟩,
  ⟨1141851,995328,0x401002010010040300c030040300c03004030040100c0100c0100401004010040100401004030040201002008020080200802008020080400807,
    [], [(8314706602,7247757312), (2078676586,1811939328)]⟩,
  ⟨1516795,995328,0x1004008040040100c0300c0300401004010040300401004030040201002008020100200802008020040300c0100c03,
    [], [(436837258,286654464), (3681657226,2415919104)]⟩,
  ⟨1624623,995328,0x401002010010040300c03004010040300c03004010040100c010040100c0100804008020080400802008020100401c0100c0300c03,
    [], [(831807370,509607936), (7486266250,4586471424), (6654458890,4076863488)]⟩,
  ⟨1587759,995328,0x401002010010040300c03004010040300c03004010040100c010040100c0100804008020080400802008020100401c0100c0300c03,
    [], [(812933002,509607936), (7316396938,4586471424), (6503463946,4076863488)]⟩,
  ⟨1919535,995328,0x401002010010040300c03004010040300c03004010040100c010040100c0100804008020080400802008020100401c0100c0300c03,
    [], [(982802314,509607936), (8845220746,4586471424), (7862418442,4076863488)]⟩,
  ⟨1575471,995328,0x1004008040040100c010040100401004030040100c010040100c01008040080200804008020100200802008020080300c0100c0100c0300c03,
    [], [(8167248010,5159780352), (3226567114,2038431744), (2419925338,1528823808), (6453134218,4076863488)]⟩,
  ⟨1936287,995328,0x100401004030040100c0300c0300c01004030040100c010040100c010040100c01008040080200804008020080400802010020080401004010070040300c0300c03,
    [], [(2349936010,1207959552), (4699872010,2415919104)]⟩,
  ⟨1435839,995328,0x4010040100c0100c0300c0300401004010040100401004010040100c0300403010020100400802008020080200802008020080200c03,
    [], [(3485153962,2415919104), (6970307914,4831838208)]⟩,
  ⟨1100703,995328,0x40100401004010040100c0100c0100c010040100c01008040080200804008040080701c030040300c0300c03,
    [], [(1902016522,1719926784), (9628958602,8707129344), (250471306,226492416)]⟩,
  ⟨1628719,995328,0x1004008040040100c010040100403004030040300c01004030040100c030040100c01004030040201002008040080201004008020100200804010020100201002008020080300c0100c0100c0300c03,
    [], [(5929989274,3623878656), (117267850,71663616)]⟩,
  ⟨1296943,995328,0x1004008040040100c010040100403004030040300c01004030040100c030040100c01004030040201002008040080201004008020100200804010020100201002008020080300c0100c0100c0300c03,
    [], [(4722029722,3623878656), (93379978,71663616)]⟩,
  ⟨1886767,995328,0x401002010010040300c03004010040300c0300c01004010040300c0100c0100401004010040100c010080400802008020080200804008040100200802008040100401c0100c0300c03,
    [], [(9159348394,4831838208), (4347112618,2293235712)]⟩,
  ⟨8074143,5971968,0x100c010040100401004010040100c01004010040300401004010040100c030040300c0100c0400804010020100400802008020080201002008020080400802008020080200802008010040100c030040300c0300c03,
    [], [(117588244906,86973087744), (872007562,644972544)]⟩,
  ⟨277663815,214990848,0x401004008040040100c0300c030040300c0100c0100c030040100c010040100c01008040080200807,
    [], [(11846989450,9172942848), (22490769034,17414258688)]⟩
]

abbrev remaining := trimmed catalog MixedAffineSourceRule.remaining
def Support (B : Nat) : Prop := sparse Nat.size remaining B = true

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem catalog_size : catalog.length = 26 := rfl
theorem omitted_count : (catalog.flatMap omittedRays).length = 63 := by decide +kernel
theorem omitted_distinct : (catalog.flatMap omittedRays).Nodup := by decide +kernel
theorem prefix_count : (catalog.flatMap prefixRays).length = 13 := by decide +kernel
theorem valid_words : catalog.all valid = true := by decide +kernel

private def known : List RequestRay := [
  ⟨912219,497664,276774058,150994944⟩,
  ⟨663387,497664,201276586,150994944⟩,
  ⟨961563,497664,145872874,75497472⟩,
  ⟨611355,497664,139117546,113246208⟩,
  ⟨943131,497664,214615018,113246208⟩,
  ⟨727743,497664,662408074,452984832⟩,
  ⟨893631,497664,813403018,452984832⟩,
  ⟨644799,497664,586910602,452984832⟩,
  ⟨976575,497664,888900490,452984832⟩,
  ⟨853999,497664,553392010,322486272⟩,
  ⟨853999,497664,1036439722,603979776⟩,
  ⟨605167,497664,392148874,322486272⟩,
  ⟨605167,497664,734449834,603979776⟩
]

open private digit unpack readRows from Collatz.Community.Ledger.TriplingMersenneSupport
open TriplingMersenneSupport (chunks initialRequests paperRequests)

/-- A bounded lookup inside one original packed block certifies paper membership. -/
private theorem paper_at (i j : Nat) (r : RequestRay) (cs : List Char)
    (hi : i < chunks.length) (hs : (chunks[i]!).2.2 = String.ofList cs)
    (hit : (readRows (chunks[i]!).1 (chunks[i]!).2.1
      (cs.foldr (fun c n => digit c + 64*n) 0))[j]? = some r) : r ∈ paperRequests := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨chunks[i]!, ?_, ?_⟩
  · rw [getElem!_pos chunks i hi]
    exact List.getElem_mem hi
  · rw [hs,unpack,String.toList_ofList]
    exact List.mem_of_getElem? hit

private theorem prefix_1478 : (⟨912219,497664,276774058,150994944⟩ : RequestRay) ∈ paperRequests :=
  paper_at 23 4 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_1481 : (⟨663387,497664,201276586,150994944⟩ : RequestRay) ∈ paperRequests :=
  paper_at 23 7 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_1659 : (⟨961563,497664,145872874,75497472⟩ : RequestRay) ∈ paperRequests :=
  paper_at 25 57 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_1750 : (⟨611355,497664,139117546,113246208⟩ : RequestRay) ∈ paperRequests :=
  paper_at 27 20 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_1755 : (⟨943131,497664,214615018,113246208⟩ : RequestRay) ∈ paperRequests :=
  paper_at 27 25 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_12727 : (⟨727743,497664,662408074,452984832⟩ : RequestRay) ∈ paperRequests :=
  paper_at 198 53 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_12731 : (⟨893631,497664,813403018,452984832⟩ : RequestRay) ∈ paperRequests :=
  paper_at 198 57 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_12735 : (⟨644799,497664,586910602,452984832⟩ : RequestRay) ∈ paperRequests :=
  paper_at 198 61 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_12739 : (⟨976575,497664,888900490,452984832⟩ : RequestRay) ∈ paperRequests :=
  paper_at 199 1 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_14314 : (⟨853999,497664,553392010,322486272⟩ : RequestRay) ∈ paperRequests :=
  paper_at 223 40 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_14315 : (⟨853999,497664,1036439722,603979776⟩ : RequestRay) ∈ paperRequests :=
  paper_at 223 41 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_14318 : (⟨605167,497664,392148874,322486272⟩ : RequestRay) ∈ paperRequests :=
  paper_at 223 44 _ _ (by decide +kernel) rfl (by decide +kernel)
private theorem prefix_14319 : (⟨605167,497664,734449834,603979776⟩ : RequestRay) ∈ paperRequests :=
  paper_at 223 45 _ _ (by decide +kernel) rfl (by decide +kernel)

private theorem known_paper {r : RequestRay} (mem : r ∈ known) : r ∈ paperRequests := by
  simp only [known,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prefix_1478
  · exact prefix_1481
  · exact prefix_1659
  · exact prefix_1750
  · exact prefix_1755
  · exact prefix_12727
  · exact prefix_12731
  · exact prefix_12735
  · exact prefix_12739
  · exact prefix_14314
  · exact prefix_14315
  · exact prefix_14318
  · exact prefix_14319

private def keptEarlier (r : RequestRay) : Bool :=
  SourcePriceReduction.keep r && !(ForwardSourceReduction.forwardTest 30 r) &&
    !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r)

theorem omitted_new : (catalog.flatMap omittedRays).all keptEarlier = true := by decide +kernel

private theorem prefix_checks : catalog.all (fun c => (prefixRays c).all (fun r =>
    known.contains r && keptEarlier r && !(erased catalog r))) = true := by decide +kernel

private theorem four_filter_mem {rs : List RequestRay} {a b c d : RequestRay → Bool} {r : RequestRay}
    (hr : r ∈ rs) (ha : a r = true) (hb : b r = true) (hc : c r = true) (hd : d r = true) :
    r ∈ (((rs.filter a).filter b).filter c).filter d :=
  List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨hr,ha⟩,hb⟩,hc⟩,hd⟩

private theorem mem_of_four_filters {rs : List RequestRay} {a b c d : RequestRay → Bool} {r : RequestRay}
    (h : r ∈ (((rs.filter a).filter b).filter c).filter d) : r ∈ rs :=
  (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp h).1).1).1).1

private theorem trimmed_mem {cs : List Cut} {rs : List RequestRay} {r : RequestRay}
    (h : r ∈ trimmed cs rs) : r ∈ rs := (List.mem_filter.mp h).1

attribute [local irreducible] TriplingMersenneSupport.paperRequests catalog known MixedAffineSourceRule.catalog

private theorem flags (c : Cut) (mc : c ∈ catalog) (r : RequestRay)
    (mr : r ∈ prefixRays c) : (known.contains r && keptEarlier r && !(erased catalog r)) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp prefix_checks c mc) r mr

private theorem known_passes {r : RequestRay} (pm : r ∈ paperRequests)
    (price : SourcePriceReduction.keep r = true) (forward : !(ForwardSourceReduction.forwardTest 30 r) = true)
    (mixed : !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog r) = true)
    (last : !(erased catalog r) = true) : r ∈ remaining :=
  four_filter_mem (rs:=paperRequests) (a:=SourcePriceReduction.keep)
    (b:=fun q => !(ForwardSourceReduction.forwardTest 30 q))
    (c:=fun q => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog q))
    (d:=fun q => !(erased catalog q)) pm price forward mixed last

private theorem purchased_kept (c : Cut) (mc : c ∈ catalog) (r : RequestRay)
    (mr : r ∈ prefixRays c) : r ∈ remaining := by
  have hr := flags c mc r mr
  simp only [keptEarlier,Bool.and_eq_true] at hr
  obtain ⟨⟨known_mem,⟨⟨price,forward⟩,mixed⟩⟩,last⟩ := hr
  have pm := known_paper (r:=r) (List.contains_iff_mem.mp known_mem)
  exact known_passes pm price forward mixed last

theorem source_rule : SourceRule remaining :=
  trimmed_rule (raw:=MixedAffineSourceRule.remaining) (cuts:=catalog)
    MixedAffineSourceRule.source_rule valid_words purchased_kept

theorem bounds : RayBounds remaining 196609 :=
  fun r mem => MixedAffineSourceRule.bounds r (trimmed_mem (cs:=catalog) (rs:=MixedAffineSourceRule.remaining) mem)

theorem remaining_mem_paper {r : RequestRay} (mem : r ∈ remaining) : r ∈ paperRequests :=
  mem_of_four_filters (rs:=paperRequests) (a:=SourcePriceReduction.keep)
    (b:=fun q => !(ForwardSourceReduction.forwardTest 30 q))
    (c:=fun q => !(MixedAffineSourceRule.covered MixedAffineSourceRule.catalog q))
    (d:=fun q => !(erased catalog q)) mem

theorem support_sub {B : Nat} (h : Support B) : MixedAffineSourceRule.Support B := by
  obtain ⟨r,mem,live⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨r,trimmed_mem (cs:=catalog) (rs:=MixedAffineSourceRule.remaining) mem,live⟩

theorem row1483_absent : (⟨663387,497664,1119466,839808⟩ : RequestRay) ∉ remaining := by
  intro mem
  have retained := (List.mem_filter.mp mem).2
  have dropped : erased catalog ⟨663387,497664,1119466,839808⟩ = true := by decide +kernel
  change !(erased catalog ⟨663387,497664,1119466,839808⟩) = true at retained
  rw [dropped] at retained
  contradiction

#print axioms valid_words
#print axioms source_rule
#print axioms bounds
#print axioms row1483_absent

end CollatzConjecture.DirectedPrefixSourceRule
