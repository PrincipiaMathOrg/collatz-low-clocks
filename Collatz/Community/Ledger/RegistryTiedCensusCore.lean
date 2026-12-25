import Collatz.Community.Ledger.RegistryTiedForwardKernel
import Collatz.Community.Ledger.RegistryHistogramComposition
import Collatz.Community.Ledger.RegistryHistogramFold
import Collatz.Community.Ledger.RegistryCanonicalHistogram


/-! A single affine pass computes the same tied-row check without rebuilding
all preceding prefixes at every clock. -/
namespace CollatzConjecture.RegistryTiedFastCheck

open Function RegistryTiedForwardKernel TriplingOneFamilySparseRequests
open TowerJumpIsCollatz (ss_even ss_odd)
open private advance_value from Collatz.Community.Ledger.RegistryTiedForwardKernel

def next (A : Affine) : Affine :=
  (shortcutStep A.1, (if A.1%2=0 then A.2 else 3*A.2)/2)

private theorem next_stride {A : Affine} {z : ℕ} (twice : A.2=2*z) :
    (next A).2 = (if A.1%2=0 then 1 else 3)*z := by
  by_cases even : A.1%2=0
  · simp only [next, ite_eq_left even, twice, one_mul]
    omega
  · simp only [next, ite_eq_right even, twice]
    omega

private theorem next_value {A : Affine} (div : 2 ∣ A.2) (t : ℕ) :
    value (next A) t=shortcutStep (value A t) := by
  obtain ⟨z,twice⟩ := div
  have before : value A t=A.1+2*(z*t) := by simp only [value,twice,Nat.mul_assoc]
  unfold value
  change shortcutStep A.1+(next A).2*t=shortcutStep (A.1+A.2*t)
  change _ = shortcutStep (value A t)
  rw [next_stride twice,before]
  by_cases even : A.1%2=0
  · rw [ite_eq_left even,one_mul,ss_even _ even,ss_even _ (by omega)]
    omega
  · rw [ite_eq_right even,ss_odd _ (by omega),ss_odd _ (by omega),Nat.mul_assoc]
    omega

private theorem next_depth {A : Affine} {j : ℕ} (div : 2^(j+1) ∣ A.2) :
    2^j ∣ (next A).2 := by
  obtain ⟨u,shape⟩ := div
  have twice : A.2=2*(2^j*u) := by rw [shape,pow_succ]; ring
  rw [next_stride twice]
  refine ⟨(if A.1%2=0 then 1 else 3)*u,?_⟩
  ring

def walk : ℕ → Affine → Affine
  | 0,A => A
  | j+1,A => walk j (next A)

private theorem walk_value {j : ℕ} {A : Affine} (div : 2^j ∣ A.2) (t : ℕ) :
    value (walk j A) t=shortcutStep^[j] (value A t) := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih =>
    have even : 2 ∣ A.2 := by
      have d : 2^1 ∣ A.2 := (pow_dvd_pow 2 (by omega : 1 ≤ j+1)).trans div
      simpa using d
    rw [walk,ih (next_depth div),next_value even,iterate_succ_apply]

private theorem walk_eq_advance {j : ℕ} {A : Affine} (div : 2^j ∣ A.2) :
    walk j A=advance j A := by
  have same (t : ℕ) : value (walk j A) t=value (advance j A) t :=
    (walk_value div t).trans (advance_value div t).symm
  have z:=same 0
  have o:=same 1
  simp only [value,Nat.mul_zero,Nat.add_zero,Nat.mul_one] at z o
  exact Prod.ext z (by omega)

def early (B : Affine) : ℕ → Affine → Bool
  | 0,_ => true
  | j+1,X => decide (ltPair B (scale 196609 X)) && early B j (next X)

private theorem early_iff (B : Affine) {j : ℕ} {X : Affine} (div : 2^j ∣ X.2) :
    early B j X=true ↔ ∀ i < j, ltPair B (scale 196609 (advance i X)) := by
  induction j generalizing X with
  | zero => simp [early]
  | succ j ih =>
    have step (i : ℕ) (hi : i < j) : advance (i+1) X=advance i (next X) := by
      have first := (pow_dvd_pow 2 (by omega : i+1 ≤ j+1)).trans div
      have rest := (pow_dvd_pow 2 (by omega : i ≤ j)).trans (next_depth div)
      rw [←walk_eq_advance first,←walk_eq_advance rest,walk]
    have zero : X=advance 0 X := walk_eq_advance (j:=0) (A:=X) (by simp)
    simp only [early,Bool.and_eq_true_iff,decide_eq_true_eq,(ih (next_depth div))]
    constructor
    · rintro ⟨start,tail⟩ i hi
      cases i with
      | zero => rwa [←zero]
      | succ i => rw [step i (by omega)]; exact tail i (by omega)
    · intro all
      refine ⟨?_,?_⟩
      · rw [zero]; exact all 0 (by omega)
      · intro i hi
        rw [←step i hi]
        exact all (i+1) (by omega)

def alignedFast (A B X : Affine) (a v : ℕ) : Bool :=
  decide (walk a A=walk v X) && early B v X &&
  (List.range 19).any (fun e => decide (
    lePair (scale (2^(a-(v+e))) B) (scale (2^(v+e-a)) A) ∧
    ltPair (scale (2^e) B) (scale 196609 A)))

private theorem aligned_eq {A B X : Affine} {a v : ℕ}
    (left : 2^a ∣ A.2) (right : 2^v ∣ X.2) : alignedFast A B X a v=aligned A B X a v := by
  apply Bool.eq_iff_iff.mpr
  simp only [alignedFast,aligned,Bool.and_eq_true_iff,decide_eq_true_eq,
    walk_eq_advance left,walk_eq_advance right,early_iff B right]
  exact and_congr (and_congr_right fun _ =>
    ⟨fun h => List.all_eq_true.mpr (fun i hi => decide_eq_true_eq.mpr (h i (List.mem_range.mp hi))),
      fun h i hi => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))⟩) Iff.rfl

def check (r : RequestRay) : Bool :=
  let a := depth r.sourceStride
  let v := depth r.parentStride
  if decide (0 < r.parentBase ∧ 2^a ∣ r.sourceStride ∧ 2^v ∣ r.parentStride) then
    alignedFast (sourcePair r) (parentPair r) (parentPair r) a v ||
    alignedFast (sourcePair r) (parentPair r) (upperPair r) a v
  else false

theorem check_eq (r : RequestRay) : check r=RegistryTiedForwardKernel.check r := by
  unfold check RegistryTiedForwardKernel.check
  dsimp only
  split
  · rename_i ready
    obtain ⟨_,src,par⟩ := of_decide_eq_true ready
    have up : 2^(depth r.parentStride) ∣ (upperPair r).2 := par.mul_left 9
    rw [aligned_eq (A:=sourcePair r) (X:=parentPair r) src par,
      aligned_eq (A:=sourcePair r) (X:=upperPair r) src up]
    simp [ready]
  · rename_i ready
    have h : decide (0 < r.parentBase ∧ 2^(depth r.sourceStride) ∣ r.sourceStride ∧
        2^(depth r.parentStride) ∣ r.parentStride)=false := by
      cases e : decide (0 < r.parentBase ∧ 2^(depth r.sourceStride) ∣ r.sourceStride ∧
          2^(depth r.parentStride) ∣ r.parentStride) <;> simp_all
    simp [h]

#print axioms check_eq
end CollatzConjecture.RegistryTiedFastCheck

/-! A checked decoded-chunk census for the tied-row certificate. -/
namespace CollatzConjecture.RegistryTiedCensusCore

open TriplingMersenneSupport TriplingOneFamilySparseRequests
open RegistryHistogramComposition RegistryHistogramFold RegistrySignatureAPI
open RegistryFastSignatures

attribute [local irreducible] paperRequests

abbrev Tally := ℕ × ℕ

def contribution (gate : Bool) (signature : Option ℕ) : Tally :=
  if gate then
    match signature with
    | none => (0,0)
    | some k => (1,(pick k).micro)
  else (0,0)

def item (r : RequestRay) : Tally := contribution (RegistryTiedForwardKernel.check r) (tag r)

def fastItem (r : RequestRay) : Tally := contribution (RegistryTiedFastCheck.check r) (tagged r)

private theorem item_eq {r : RequestRay} (h : witness r=true) : item r=fastItem r := by
  unfold item fastItem
  rw [RegistryTiedFastCheck.check_eq,tag_eq h]

def sumTally : List Tally → Tally
  | [] => (0,0)
  | u::us => let s:=sumTally us; (u.1+s.1,u.2+s.2)

private theorem sum_first (xs : List Tally) : (sumTally xs).1 = (xs.map Prod.fst).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumTally,ih,List.map_cons,List.sum_cons]

private theorem sum_second (xs : List Tally) : (sumTally xs).2 = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumTally,ih,List.map_cons,List.sum_cons]

private theorem flat_sum {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum=(xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem flat_tally {α β : Type} (xs : List α) (f : α → List β) (g : β → Tally) :
    sumTally ((xs.flatMap f).map g) = sumTally (xs.map fun x => sumTally ((f x).map g)) := by
  apply Prod.ext
  · simp only [sum_first,List.map_map,Function.comp_def]
    exact flat_sum xs f (fun y => (g y).1)
  · simp only [sum_second,List.map_map,Function.comp_def]
    exact flat_sum xs f (fun y => (g y).2)

/-- The first nonzero ray is outside the compressed chunk list. -/
theorem initial : item mersenneRay=(1,5260635) := by
  rw [item_eq initial_witness]
  decide_cbv

def testChunk (i : ℕ) (expected : Tally) : Bool :=
  let rs := rowsAt i
  rs.all witness && decide (sumTally (rs.map fastItem)=expected)

theorem chunk_sound {i : ℕ} {expected : Tally} (h : testChunk i expected=true) :
    sumTally ((rowsAt i).map item)=expected := by
  have both := Bool.and_eq_true_iff.mp h
  have same : (rowsAt i).map item=(rowsAt i).map fastItem := by
    apply List.map_congr_left
    intro r mem
    exact item_eq (List.all_eq_true.mp both.1 r mem)
  rw [same]
  exact of_decide_eq_true both.2

def untiedCharge (r : RequestRay) : ℕ :=
  if RegistryTiedForwardKernel.check r then 0 else charge (fun e => e.micro) r

private theorem item_weight (r : RequestRay) :
    (item r).2+untiedCharge r=charge (fun e => e.micro) r := by
  by_cases h : RegistryTiedForwardKernel.check r=true
  · cases ht : tag r <;> simp [item,contribution,untiedCharge,charge,h,ht]
  · cases ht : tag r <;> simp [item,contribution,untiedCharge,h]

private theorem tally_shape {α β : Type} (rs : List β) (head : β) (ids : List α)
    (rays : α → List β) (f : β → Tally) (expected : α → Tally) (first : Tally)
    (shape : rs=head::ids.flatMap rays) (initialItem : f head=first)
    (each : ∀ i ∈ ids, sumTally ((rays i).map f)=expected i) :
    sumTally (rs.map f)=sumTally (first::ids.map expected) := by
  rw [shape,List.map_cons,initialItem]
  have reg : (ids.map fun i => sumTally ((rays i).map f)) = ids.map expected :=
    List.map_congr_left each
  simp only [sumTally,flat_tally,reg]

/-- Combine abstract list tallies using the landed decoded-tail identity. -/
theorem aggregate (expected : ℕ → Tally)
    (checks : ∀ i < 295, testChunk i (expected i)=true) :
    sumTally (paperRequests.tail.map item) = sumTally ((1,5260635)::(List.range 295).map expected) :=
  tally_shape paperRequests.tail mersenneRay (List.range 295) rowsAt item expected (1,5260635)
    physical_tail initial (fun i hi => chunk_sound (checks i (List.mem_range.mp hi)))

theorem score (counts : sumTally (paperRequests.tail.map item)=(10518,50802743)) :
    (paperRequests.tail.map (fun r => (item r).1)).sum=10518 ∧
    (paperRequests.tail.map untiedCharge).sum=79444490 := by
  have tc := congrArg Prod.fst counts
  have tw := congrArg Prod.snd counts
  simp only [sum_first,sum_second,List.map_map,Function.comp_def] at tc tw
  refine ⟨tc,?_⟩
  have split : ∀ rs : List RequestRay,
      (rs.map fun r => (item r).2).sum+(rs.map untiedCharge).sum =
        (rs.map (charge (fun e => e.micro))).sum := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons]
      have h := item_weight r
      omega
  have totalWeight := total RegistryCanonicalHistogram.registry_perm (fun e => e.micro)
  rw [RegistryWeightTable.price_sum] at totalWeight
  have balance := split paperRequests.tail
  omega

def expected : Array Tally := #[
  (57,4714186), (42,538255), (40,1379693), (55,1436931), (58,4721552), (50,591249), (58,180469), (55,3904124), (56,5929134), (53,7865632),
  (47,55932), (34,20341), (38,5688), (35,14222), (29,8386), (34,8712), (31,9203), (23,5388), (36,17289), (38,95028),
  (28,10741), (26,8002), (27,5941), (32,4519), (24,3322), (35,27060), (44,26961), (33,12637), (35,10828), (44,15123),
  (64,20957), (41,38471), (30,34094), (47,22762), (21,4618), (22,3590), (31,5993), (36,15558), (33,9044), (39,14342),
  (40,23695), (35,12608), (33,6525), (31,17872), (28,5963), (35,11847), (25,15074), (26,29230), (35,49341), (40,14470),
  (32,20582), (20,16743), (51,63422), (34,26395), (35,39370), (33,10410), (41,28860), (35,21821), (23,18592), (29,265990),
  (32,20740), (55,35212), (64,29388), (64,28868), (62,12339), (48,7902), (32,6190), (32,7536), (44,6541), (41,16286),
  (55,32181), (33,12459), (52,22416), (40,19767), (59,31123), (40,51737), (56,25139), (55,42754), (42,23583), (59,26545),
  (38,19386), (45,39153), (55,43434), (55,29043), (43,74124), (49,71439), (43,32164), (56,45068), (46,24339), (43,21423),
  (47,28533), (39,31012), (47,26669), (42,21926), (47,46138), (35,86311), (38,218461), (55,79633), (43,98568), (60,44178),
  (50,33176), (36,24629), (50,38929), (27,82778), (52,55057), (41,154931), (61,51075), (56,42759), (42,348749), (41,333256),
  (32,61284), (54,31938), (39,51015), (53,52692), (38,83074), (39,44013), (44,26257), (55,40056), (46,21247), (55,30995),
  (58,32265), (44,25218), (38,34250), (42,94759), (43,102236), (53,32679), (55,30710), (25,36267), (25,205610), (27,661680),
  (29,24715), (30,15359), (24,27152), (27,3694), (28,17874), (32,7116), (28,8217), (26,3543), (33,10449), (24,22279),
  (25,11046), (31,4763), (26,2672), (26,193141), (32,20761), (31,27130), (45,2384), (47,2060), (42,2810), (37,8940),
  (28,9067), (23,1275), (9,59), (45,1648), (28,3321), (31,9973), (38,4731), (36,73865), (35,47967), (34,8691),
  (32,1461), (27,67352), (29,15911), (33,2060), (31,11030), (21,3348), (26,6330), (31,4324), (26,4708), (18,3100),
  (33,51239), (27,69624), (32,1296), (33,145919), (34,47850), (26,6480), (26,105945), (20,329197), (25,8257), (25,332252),
  (30,320104), (30,9157), (37,5170), (19,34580), (26,2905), (28,2022), (22,2565), (22,26378), (23,3534), (28,6252),
  (25,12755), (23,216329), (24,5529), (19,1712), (22,42612), (16,6430), (20,4402), (19,2410), (22,1264), (24,315),
  (24,2693), (20,11827), (18,2857), (19,5193), (26,56496), (20,4042187), (24,12253), (27,38726), (26,29341), (19,37139),
  (27,3585), (30,3749), (21,7384), (33,29547), (16,3712), (23,3243), (14,2886), (18,8178), (15,121631), (22,22847),
  (25,9170), (25,5609), (26,2780), (29,9924), (28,28607), (34,2946), (26,22898), (38,89346), (38,17545), (43,13984),
  (41,53716), (36,18141), (33,5778), (11,1832), (26,2438), (32,34688), (29,8862), (25,23161), (22,26279), (28,9795),
  (30,3107), (30,5852), (42,1406), (42,5138), (50,31238), (43,12957), (44,18465), (41,14325), (37,25651), (40,22319),
  (46,2010), (49,2692), (39,1348), (36,1256), (39,2680), (41,3641), (33,1612), (36,5600), (36,29725), (37,1024),
  (30,3780), (40,2723), (32,641376), (37,3482), (43,7997), (28,712), (32,4326), (36,3108), (40,816), (27,949),
  (30,406639), (26,2936), (21,4661), (38,3051), (41,2673), (44,1203), (33,2689), (27,602), (25,12653), (31,1943),
  (44,1568), (47,797), (48,807), (56,833), (34,366), (39,1934), (43,599), (45,1076), (38,377), (32,191),
  (49,904), (50,216), (53,121), (49,89), (3,3)
]

def testBlock (start size : ℕ) : Bool :=
  (List.range size).all fun j => testChunk (start+j) expected[start+j]!

theorem member_block {start size i : ℕ} (verified : testBlock start size=true)
    (low : start ≤ i) (high : i < start+size) : testChunk i expected[i]! = true := by
  have index : i-start ∈ List.range size := List.mem_range.mpr (by omega)
  have hit := List.all_eq_true.mp verified (i-start) index
  simpa only [show start+(i-start)=i by omega] using hit


/-- Individual kernel checks compose into a block without replaying it. -/
theorem block_from_chunks {start size : ℕ}
    (each : ∀ j < size, testChunk (start+j) expected[start+j]! = true) :
    testBlock start size=true :=
  List.all_eq_true.mpr fun j mem => each j (List.mem_range.mp mem)

#print axioms aggregate
#print axioms score
end CollatzConjecture.RegistryTiedCensusCore
