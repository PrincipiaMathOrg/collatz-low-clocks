import Collatz.Community.Ledger.Row314SeamUniversal
import Mathlib.Data.Finset.Card
import Collatz.Community.Ledger.Row314Ray29Duration43

namespace CollatzConjecture.Row314TerminalPalette
open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (First run)
open Row314Ray29Seam (donorIndex)

def point (j : ℕ) : ℕ := ray29 (donorIndex (3+6*j))

private def tick (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2

private theorem tick_eq (x : ℕ) : tick x = CoefficientForms.shortcut x := rfl

private theorem next (h x : ℕ) : run (h+1) x = CoefficientForms.shortcut (run h x) := rfl
private theorem run_add (a b x : ℕ) : run (a+b) x = run b (run a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg CoefficientForms.shortcut ih

private theorem iterate_eq (h n : ℕ) : run h n = shortcutStep^[h] n := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [next,ih,Function.iterate_succ_apply']
    change (if _%2=0 then _ else _) = (if Even _ then _ else _)
    simp only [Nat.even_iff]

private def entry (r : ℕ) : ℕ := ((0x66859a0222c88a0b642d80b642d80b642cf03cc0f203cc0ee03cc0f203cc0ec03cc0ec0144050014405003cc0e903cc0e9006c01a0144050222c803014404c014404c014404c0b642a2006c01a0b6429c006c01a0b64295014404a014404a014404a002400800240080b64287006c01a0b6427e0b6427e0144047014404703cc0d10144047006c017014404703cc0ce03cc0ce0024008002400803cc0ca03cc0ca014404300240080b642510b64251006c016006c0160144041006c0160144040006c01603cc0be00240070024007002400703cc0bc03cc0bc014403e0024008222c66803cc0b603cc0b603cc0b603cc0b3006c014014403b006c01403cc0af03cc0af006c014006c014006c013006c013006c013006c01403cc0a701440380144038014403803cc0a4000c002222c5b1000c0020b641df03cc0a103cc0a103cc0a10144035014403503cc09b000c002222c55703cc09803cc09803cc0980b641bd006c0110144031006c011006c010006c010006c011006c011014402f014402f014402f006c01103cc08903cc0890024005002400503cc08600240050b6418b0024005014402b014402c014402c014402c006c00e006c00e03cc07d000c002222c4450b6416c03cc07903cc07903cc07601440280b6415e014402801440260144026006c00d006c00d014402501440250024004006c00d0b6413f03cc06b03cc06b03cc06b03cc067002400403cc0650024004222c37a006c00b006c00b006c00b006c00b006c00b03cc05e002400403cc05b03cc05b006c00a006c00a0b64107006c00a014401d006c00a014401c014401c000c001000c0010b640f20b640f203cc050000c00103cc04c03cc04c014401a014401a006c008014401a03cc047014401a0b640ce006c008006c008006c00801440160144016006c007000c0010b640b60b640b6014401401440140144013014401403cc03801440140b640a10b640a10024002002400201440110144011014401100240020b64089006c005006c005006c005014400e00240020b64079002400203cc026014400d014400d014400d006c004006c004014400b00240020b6405b014400a014400a014400a222c0f2002400103cc01a0024001014400801440080024001002400103cc01403cc014006c002002400101440050144005006c002006c0020144004006c00203cc00a006c00203cc008006c001006c001006c0010144002014400201440010004000 : ℕ) >>> (28*r)) % 2^28
private def jump (x : ℕ) : ℕ :=
  let w := entry (x%256)
  w%16384 + (w/16384)*(x/256)

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

private theorem tableOk : ∀ r : Fin 256,
    entry r % 16384 = run 8 r ∧ entry r / 16384 = shortcutSlope 8 r := by decide +kernel

private theorem jump_ok (x : ℕ) : jump x = run 8 x := by
  let r : Fin 256 := ⟨x%256, Nat.mod_lt x (by decide)⟩
  obtain ⟨h,o⟩ := tableOk r
  change entry (x%256)%16384 = run 8 (x%256) at h
  change entry (x%256)/16384 = shortcutSlope 8 (x%256) at o
  unfold jump
  simp only [h,o]
  have q : x%256+2^8*(x/256)=x := Nat.mod_add_div x 256
  conv_rhs => rw [← q,iterate_eq,shortcutIterate_add_pow,← iterate_eq]

private def blocks : ℕ → ℕ → ℕ
  | 0,x => x
  | b+1,x => blocks b (jump x)

private theorem blocks_ok (b x : ℕ) : blocks b x = run (8*b) x := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    rw [blocks,ih,jump_ok,show 8*(b+1)=8+8*b by omega,run_add]

private def firstAt (h x : ℕ) : Bool :=
  decide (2 ≤ h) && (run ((h-2)%8) (blocks ((h-2)/8) x) == 4)

private theorem sound {h x : ℕ} (ok : firstAt h x = true) : First x h := by
  obtain ⟨hh,endAt⟩ := Bool.and_eq_true_iff.mp ok
  have hh : 2 ≤ h := of_decide_eq_true hh
  have hc : run ((h-2)%8) (blocks ((h-2)/8) x) = 4 := (by simpa using endAt)
  rw [blocks_ok,← run_add,show 8*((h-2)/8)+(h-2)%8 = h-2 by omega] at hc
  have above : 2 < run (h-2) x := by omega
  have last : First (run (h-2) x) 2 := by
    rw [hc]
    refine ⟨rfl, ?_⟩
    intro j small
    have alt : j=0 ∨ j=1 := by omega
    rcases alt with rfl|rfl <;> decide
  simpa [show h-2+2=h by omega] using CollatzSameClockFirstHit.prepend above last

private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | j, h :: hs => firstAt h (point j) && check (j+1) hs

private theorem readRow {xs : List ℕ} {start i : ℕ}
    (allRows : check start xs = true) (bound : i < xs.length) :
    First (point (start+i)) xs[i] := by
  induction xs generalizing start i with
  | nil => simp at bound
  | cons h hs ih =>
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp allRows
    cases i with
    | zero => simpa using sound one
    | succ i =>
      have small : i < hs.length := by simpa using bound
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih tail small

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

private theorem check_append (s : ℕ) (a b : List ℕ) :
    check s (a++b) = (check s a && check (s+a.length) b) := by
  induction a generalizing s with
  | nil => simp [check]
  | cons h t ih =>
    simp only [List.cons_append, check, ih, List.length_cons]
    rw [show s+1+t.length = s+(t.length+1) by omega]
    exact Bool.and_assoc _ _ _ |>.symm

private def page0 : List ℕ := [622,547,792,550,693,438,665,708]
private theorem checked0 : check 0 page0 = true := by decide +kernel
private def page1 : List ℕ := [640,515,840,539,520,674,617,598]
private theorem checked1 : check 8 page1 = true := by decide +kernel
private def page2 : List ℕ := [614,682,722,703,627,551,578,643]
private theorem checked2 : check 16 page2 = true := by decide +kernel
private def page3 : List ℕ := [735,781,621,629,591,637,656,653]
private theorem checked3 : check 24 page3 = true := by decide +kernel
private def page4 : List ℕ := [645,496,707,585,547,566,612,544]
private theorem checked4 : check 32 page4 = true := by decide +kernel
private def page5 : List ℕ := [796,609,739,647,655,723,625,666]
private theorem checked5 : check 40 page5 = true := by decide +kernel
private def page6 : List ℕ := [644,725,576,636,503,622,779,668]
private theorem checked6 : check 48 page6 = true := by decide +kernel
private def page7 : List ℕ := [714,584,581,649,600,654,619,635]
private theorem checked7 : check 56 page7 = true := by decide +kernel
private def page8 : List ℕ := [749,654,700,719,643,887,670,581]
private theorem checked8 : check 64 page8 = true := by decide +kernel
private def page9 : List ℕ := [678,597,640,686,491,705,716,713]
private theorem checked9 : check 72 page9 = true := by decide +kernel
private def page10 : List ℕ := [732,713,461,759,480,651,851,694]
private theorem checked10 : check 80 page10 = true := by decide +kernel
private def page11 : List ℕ := [740,824,748,534,645,775,615,737]
private theorem checked11 : check 88 page11 = true := by decide +kernel
private def page12 : List ℕ := [496,859,642,542,707,756,558,680]
private theorem checked12 : check 96 page12 = true := by decide +kernel
private def page13 : List ℕ := [604,585,753,612,845,715,780,658]
private theorem checked13 : check 104 page13 = true := by decide +kernel
private def page14 : List ℕ := [593,704,501,696,482,631,517,723]
private theorem checked14 : check 112 page14 = true := by decide +kernel
private def page15 : List ℕ := [715,853,731,609,772,563,655,712]
private theorem checked15 : check 120 page15 = true := by decide +kernel
private def page16 : List ℕ := [712,639,747,617,636,617,644,560]
private theorem checked16 : check 128 page16 = true := by decide +kernel
private def page17 : List ℕ := [598,671,774,793,633,571,690,709]
private theorem checked17 : check 136 page17 = true := by decide +kernel
private def page18 : List ℕ := [885,495,728,511,782,579,576,763]
private theorem checked18 : check 144 page18 = true := by decide +kernel
private def page19 : List ℕ := [744,584,636,706,706,771,682,782]
private theorem checked19 : check 152 page19 = true := by decide +kernel
private def page20 : List ℕ := [595,798,481,733,630,668,603,527]
private theorem checked20 : check 160 page20 = true := by decide +kernel
private def page21 : List ℕ := [554,611,657,652,554,665,416,600]
private theorem checked21 : check 168 page21 = true := by decide +kernel
private def page22 : List ℕ := [760,573,627,481,638,684,516,692]
private theorem checked22 : check 176 page22 = true := by decide +kernel
private def page23 : List ℕ := [627,795,692,711,551,654,619,765]
private theorem checked23 : check 184 page23 = true := by decide +kernel
private def page24 : List ℕ := [730,814,597,906,776,643,597,700]
private theorem checked24 : check 192 page24 = true := by decide +kernel
private def page25 : List ℕ := [676,654,513,673,643,757,486,605]
private theorem checked25 : check 200 page25 = true := by decide +kernel
private def page26 : List ℕ := [708,589,868,857,624,586,475,735]
private theorem checked26 : check 208 page26 = true := by decide +kernel
private def page27 : List ℕ := [624,646,632,627,594,724,624,608]
private theorem checked27 : check 216 page27 = true := by decide +kernel
private def page28 : List ℕ := [640,537,743,605,716,570,594,686]
private theorem checked28 : check 224 page28 = true := by decide +kernel
private def page29 : List ℕ := [827,648,594,743,743,705,594,613]
private theorem checked29 : check 232 page29 = true := by decide +kernel
private def page30 : List ℕ := [640,667,648,629,583,751,629,640]
private theorem checked30 : check 240 page30 = true := by decide +kernel
private def page31 : List ℕ := [572,564,583,564,740,805,656,618]
private theorem checked31 : check 248 page31 = true := by decide +kernel
private def page32 : List ℕ := [667,599,545,675,675,648,694,610]
private theorem checked32 : check 256 page32 = true := by decide +kernel
private def page33 : List ℕ := [553,637,637,762,797,553,683,496]
private theorem checked33 : check 264 page33 = true := by decide +kernel
private def page34 : List ℕ := [477,702,515,504,580,607,710,664]
private theorem checked34 : check 272 page34 = true := by decide +kernel
private def page35 : List ℕ := [569,607,618,718,534,645,737,615]
private theorem checked35 : check 280 page35 = true := by decide +kernel
private def page36 : List ℕ := [802,596,767,737,569,447,737,615]
private theorem checked36 : check 288 page36 = true := by decide +kernel
private def page37 : List ℕ := [672,512,718,615,428,783,829,680]
private theorem checked37 : check 296 page37 = true := by decide +kernel
private def page38 : List ℕ := [588,523,626,669,669,626,558,566]
private theorem checked38 : check 304 page38 = true := by decide +kernel
private def page39 : List ℕ := [829,702,585,680,791,699,569,631]
private theorem checked39 : check 312 page39 = true := by decide +kernel
private def page40 : List ℕ := [921,585,650,623,569,447,661,715]
private theorem checked40 : check 320 page40 = true := by decide +kernel
private def page41 : List ℕ := [715,669,650,631,807,639,669,704]
private theorem checked41 : check 328 page41 = true := by decide +kernel
private def page42 : List ℕ := [593,742,742,642,658,677,742,593]
private theorem checked42 : check 336 page42 = true := by decide +kernel
private def page43 : List ℕ := [742,631,837,631,750,550,566,685]
private theorem checked43 : check 344 page43 = true := by decide +kernel
private def page44 : List ℕ := [615,585,563,742,498,593,769,428]
private theorem checked44 : check 352 page44 = true := by decide +kernel
private def page45 : List ℕ := [555,479,704,444,666,642,742,647]
private theorem checked45 : check 360 page45 = true := by decide +kernel
private def page46 : List ℕ := [880,723,571,712,571,712,555,693]
private theorem checked46 : check 368 page46 = true := by decide +kernel
private def page47 : List ℕ := [604,769,674,685,617,701,609,842]
private theorem checked47 : check 376 page47 = true := by decide +kernel
private def page48 : List ℕ := [636,682,804,777,636,823,571,682]
private theorem checked48 : check 384 page48 = true := by decide +kernel
private def page49 : List ℕ := [663,655,758,701,612,617,528,831]
private theorem checked49 : check 392 page49 = true := by decide +kernel
private def page50 : List ℕ := [563,693,804,579,747,774,877,606]
private theorem checked50 : check 400 page50 = true := by decide +kernel
private def page51 : List ℕ := [663,579,636,728,655,671,712,552]
private theorem checked51 : check 408 page51 = true := by decide +kernel
private def page52 : List ℕ := [606,655,674,536,717,606,579,598]
private theorem checked52 : check 416 page52 = true := by decide +kernel
private def page53 : List ℕ := [701,709,663,839,666,617,671,671]
private theorem checked53 : check 424 page53 = true := by decide +kernel
private def page54 : List ℕ := [533,633,774,579,595,717,484,690]
private theorem checked54 : check 432 page54 = true := by decide +kernel
private def page55 : List ℕ := [568,576,717,576,595,633,633,736]
private theorem checked55 : check 440 page55 = true := by decide +kernel
private def page56 : List ℕ := [698,595,679,614,606,801,820,614]
private theorem checked56 : check 448 page56 = true := by decide +kernel
private def page57 : List ℕ := [641,652,519,603,595,606,720,511]
private theorem checked57 : check 456 page57 = true := by decide +kernel
private def page58 : List ℕ := [557,706,668,622,701,617,920,790]
private theorem checked58 : check 464 page58 = true := by decide +kernel
private def page59 : List ℕ := [603,568,706,598,514,714,725,633]
private theorem checked59 : check 472 page59 = true := by decide +kernel
private def page60 : List ℕ := [779,557,603,695,798,687,576,725]
private theorem checked60 : check 480 page60 = true := by decide +kernel
private def page61 : List ℕ := [752,733,863,527,695,760,649,882]
private theorem checked61 : check 488 page61 = true := by decide +kernel
private def page62 : List ℕ := [695,630,695,611,592,722,565,695]
private theorem checked62 : check 496 page62 = true := by decide +kernel
private def page63 : List ℕ := [714,538]
private theorem checked63 : check 504 page63 = true := by decide +kernel

def heights : List ℕ := page0 ++ (page1 ++ (page2 ++ (page3 ++ (page4 ++ (page5 ++ (page6 ++ (page7 ++ (page8 ++ (page9 ++ (page10 ++ (page11 ++ (page12 ++ (page13 ++ (page14 ++ (page15 ++ (page16 ++ (page17 ++ (page18 ++ (page19 ++ (page20 ++ (page21 ++ (page22 ++ (page23 ++ (page24 ++ (page25 ++ (page26 ++ (page27 ++ (page28 ++ (page29 ++ (page30 ++ (page31 ++ (page32 ++ (page33 ++ (page34 ++ (page35 ++ (page36 ++ (page37 ++ (page38 ++ (page39 ++ (page40 ++ (page41 ++ (page42 ++ (page43 ++ (page44 ++ (page45 ++ (page46 ++ (page47 ++ (page48 ++ (page49 ++ (page50 ++ (page51 ++ (page52 ++ (page53 ++ (page54 ++ (page55 ++ (page56 ++ (page57 ++ (page58 ++ (page59 ++ (page60 ++ (page61 ++ (page62 ++ (page63)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem glue {s t : ℕ} {a b : List ℕ}
    (ha : check s a = true) (len : s+a.length=t) (hb : check t b = true) :
    check s (a++b) = true := by
  rw [check_append,ha,len,hb]
  rfl

private theorem checked : check 0 heights = true :=
  glue checked0 rfl (glue checked1 rfl (glue checked2 rfl (glue checked3 rfl (glue checked4 rfl (glue checked5 rfl (glue checked6 rfl (glue checked7 rfl (glue checked8 rfl (glue checked9 rfl (glue checked10 rfl (glue checked11 rfl (glue checked12 rfl (glue checked13 rfl (glue checked14 rfl (glue checked15 rfl (glue checked16 rfl (glue checked17 rfl (glue checked18 rfl (glue checked19 rfl (glue checked20 rfl (glue checked21 rfl (glue checked22 rfl (glue checked23 rfl (glue checked24 rfl (glue checked25 rfl (glue checked26 rfl (glue checked27 rfl (glue checked28 rfl (glue checked29 rfl (glue checked30 rfl (glue checked31 rfl (glue checked32 rfl (glue checked33 rfl (glue checked34 rfl (glue checked35 rfl (glue checked36 rfl (glue checked37 rfl (glue checked38 rfl (glue checked39 rfl (glue checked40 rfl (glue checked41 rfl (glue checked42 rfl (glue checked43 rfl (glue checked44 rfl (glue checked45 rfl (glue checked46 rfl (glue checked47 rfl (glue checked48 rfl (glue checked49 rfl (glue checked50 rfl (glue checked51 rfl (glue checked52 rfl (glue checked53 rfl (glue checked54 rfl (glue checked55 rfl (glue checked56 rfl (glue checked57 rfl (glue checked58 rfl (glue checked59 rfl (glue checked60 rfl (glue checked61 rfl (glue checked62 rfl checked63))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem count : heights.length = 506 := by decide +kernel
theorem distinct : heights.toFinset.card = 273 := by decide +kernel

theorem physical (i : ℕ) (small : i < heights.length) : First (point i) heights[i] := by
  simpa using readRow (start := 0) checked small

/-- Every proposed terminal palette before an actual missing first hit contains
all 273 verified durations. This allows earlier nonreaching inputs. -/
theorem palette {m : ℕ} (missing : ∀ h, ¬ First (point m) h) (U : Finset ℕ)
    (envelope : ∀ j < m, ∀ h, First (point j) h → h ∈ U) : 273 ≤ U.card := by
  have late : heights.length ≤ m := by
    by_contra! earlier
    exact missing _ (physical m earlier)
  rw [← distinct]
  apply Finset.card_le_card
  intro h mem
  have member : h ∈ heights := List.mem_toFinset.mp mem
  obtain ⟨i,small,eq⟩ := List.mem_iff_getElem.mp member
  exact eq ▸ envelope i (by omega) _ (physical i small)

/-- The 506 measured buyers are in a single representative family for both goals. -/
theorem goals_iff_point : Row314RayFirstFailureCriteria.Goals ↔ ∀ j, ReachesOne (point j) := by
  let a := point 0
  have unit : a%3 ≠ 0 := by decide
  have onRay (j : ℕ) : point j = Row314SeamUniversal.parameter a 93 12 j := by
    change 5004055690642+2972033482752*(205094886359985738560+295147905179352825856*(3+6*j)) =
      (5004055690642+2972033482752*(205094886359985738560+295147905179352825856*3))+2^93*3^12*j
    ring
  simp only [onRay]
  exact Row314SeamUniversal.goals_iff_mixed a 93 12 unit

/-- A bound for just the genuine first failed representative would suffice. -/
theorem goals_of_cap
    (cap : ∀ m, (∀ j < m, ReachesOne (point j)) → ¬ ReachesOne (point m) →
      ∃ U : Finset ℕ, U.card ≤ 272 ∧
        ∀ j < m, ∀ h, First (point j) h → h ∈ U) :
    Row314RayFirstFailureCriteria.Goals := by
  apply goals_iff_point.mpr
  intro m
  induction m using Nat.strong_induction_on with
  | ind m prior =>
    by_contra failed
    obtain ⟨U,size,envelope⟩ := cap m prior failed
    have missing : ∀ h, ¬ First (point m) h := by
      intro h hit
      exact failed ((reachesOne_iff_shortcut _).mpr ⟨h, (iterate_eq h _).symm.trans hit.1⟩)
    have lower := palette missing U envelope
    omega

#print axioms physical
#print axioms distinct
#print axioms palette
#print axioms goals_iff_point
#print axioms goals_of_cap

end CollatzConjecture.Row314TerminalPalette

namespace CollatzConjecture.Row314TerminalTranscript
open CollatzSequentialRay (state event)
open CollatzSameClockFirstHit (run First)
open CoefficientForms (shortcut Hits hits_step)
open CollatzCompletionExponent (Model ones)
open Row314TerminalPalette (point heights)
open Row314Ray29Duration43 (Gap)
open Row314RayFirstFailureCriteria (Goals)

set_option maxRecDepth 9000

private theorem init_pos (i : ℕ) : point i ≠ 1 := by
  change 5004055690642+2972033482752*(205094886359985738560+295147905179352825856*(3+6*i)) ≠ 1
  omega

private theorem state_step (t : ℕ) : state point (t+1) =
    (if shortcut (state point t).2 = 1 then
      ((state point t).1+1, point ((state point t).1+1))
     else ((state point t).1, shortcut (state point t).2)) := rfl

private theorem before {x h n t : ℕ} (hit : First x h)
    (init : state point t = (n,x)) {i : ℕ} (early : i < h) :
    state point (t+i) = (n,run i x) := by
  induction i with
  | zero => exact init
  | succ i ih =>
    have prev := ih (by omega)
    have ne : shortcut (run i x) ≠ 1 := hit.2 (i+1) early
    rw [show t+(i+1)=(t+i)+1 by omega, state_step,prev]
    exact ite_eq_right ne

private theorem gaps {hs : List ℕ} {n t E : ℕ}
    (clocks : ∀ (i : ℕ) (hi : i < hs.length), First (point (n+i)) hs[i])
    (init : state point t=(n,point n))
    (left : t=0 ∨ E.testBit t=true)
    (agree : ∀ j < hs.sum, E.testBit (t+j+1)=true ↔ event point (t+j)) :
    ∀ h ∈ hs, Gap E h := by
  induction hs generalizing n t with
  | nil => simp
  | cons h hs ih =>
    have hit : First (point n) h := by
      exact clocks 0 (by simp)
    have pos : h ≠ 0 := by
      rintro rfl
      exact init_pos n hit.1
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
    have atK := before hit init (show k < k+1 by omega)
    have now : event point (t+k) := by
      unfold event
      rw [atK]
      exact hit.1
    have bit := (agree k (by simp; omega)).mpr now
    have next : state point (t+k+1)=(n+1,point (n+1)) := by
      rw [state_step,atK]
      simp only [ite_eq_left (show shortcut (run k (point n))=1 from hit.1)]
    have first : Gap E (k+1) := by
      refine ⟨t,k,rfl,left,bit,?_⟩
      intro j small
      apply Bool.eq_false_iff.mpr
      intro occupied
      have ev := (agree j (by simp; omega)).mp occupied
      unfold event at ev
      rw [before hit init (by omega : j < k+1)] at ev
      exact hit.2 (j+1) (by omega) ev
    intro u mem
    rcases List.mem_cons.mp mem with eq | tail
    · exact eq ▸ first
    · apply ih (n := n+1) (t := t+k+1) _ next (Or.inr bit) _ u tail
      · intro i hi
        have ht : First (point (n+(i+1))) hs[i] := clocks (i+1) (by simpa using hi)
        rwa [show n+1+i=n+(i+1) by omega]
      · intro j hj
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          agree (k+1+j) (by simp; omega)

theorem horizon : heights.sum = 331470 := by decide +kernel

/-- Any integer agreeing on this finite block has at least 273 distinct bit gaps. -/
theorem prefix_palette (E : ℕ) (agree : ∀ j < 331470,
    E.testBit (j+1)=true ↔ event point j) (U : Finset ℕ)
    (cover : ∀ d, Gap E d → d ∈ U) : 273 ≤ U.card := by
  have inside : ∀ h ∈ heights, Gap E h := by
    refine gaps (n := 0) (t := 0) ?_ rfl (Or.inl rfl) ?_
    · intro i hi
      simpa using Row314TerminalPalette.physical i hi
    · simpa only [Nat.zero_add,horizon] using agree
  rw [← Row314TerminalPalette.distinct]
  exact Finset.card_le_card (fun h mem => cover h (inside h (List.mem_toFinset.mp mem)))

theorem finite_mismatch {E : ℕ} {U : Finset ℕ} (small : U.card ≤ 272)
    (cover : ∀ d, Gap E d → d ∈ U) :
    ∃ j < 331470, ¬ (E.testBit (j+1)=true ↔ event point j) := by
  by_contra! no
  have contradiction := prefix_palette E no U cover
  omega

private theorem sameStep (n : ℕ) : shortcut n = shortcutStep n := by
  change (if n%2=0 then _ else _) = (if Even n then _ else _)
  simp only [Nat.even_iff]

private theorem hits_iff (n : ℕ) : Hits n ↔ ReachesOne n := by
  constructor
  · intro h
    induction h with
    | one => exact (reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩
    | @before n _ ih =>
      apply (OneFamilyChainEndToEnd.reachesOne_shortcut_invariant n).mpr
      simpa only [sameStep] using ih
  · intro h
    obtain ⟨k,e⟩ := (reachesOne_iff_shortcut n).mp h
    have inv (x : ℕ) : Hits x ↔ Hits (shortcutStep x) := by
      simpa only [sameStep] using hits_step x
    apply (OneFamilyChainEndToEnd.label_iterate inv k n).mpr
    rw [e]
    exact Hits.one

theorem goals_iff_no_exponent : Goals ↔ ¬∃ E, Model point E := by
  rw [Row314TerminalPalette.goals_iff_point,CollatzCompletionExponent.exists_iff _ init_pos]
  constructor
  · rintro all ⟨i,bad⟩
    exact bad ((hits_iff _).mpr (all i))
  · intro none i
    exact (hits_iff _).mp (Classical.byContradiction (fun bad => none ⟨i,bad⟩))

theorem first_nonreaching {E : ℕ} (model : Model point E) :
    (∀ j < ones E, ReachesOne (point j)) ∧ ¬ ReachesOne (point (ones E)) := by
  obtain ⟨prior,bad⟩ := CollatzCompletionExponent.first _ init_pos model
  exact ⟨fun j hj => (hits_iff _).mp (prior j hj),fun h => bad ((hits_iff _).mpr h)⟩

theorem goals_of_gap_cap
    (cap : ∀ E, Model point E → ∃ U : Finset ℕ, U.card ≤ 272 ∧
      ∀ d, Gap E d → d ∈ U) : Goals := by
  apply goals_iff_no_exponent.mpr
  rintro ⟨E,model⟩
  obtain ⟨U,small,cover⟩ := cap E model
  obtain ⟨j,_,bad⟩ := finite_mismatch small cover
  exact bad (model.2 j)

#print axioms finite_mismatch
#print axioms goals_iff_no_exponent
#print axioms goals_of_gap_cap
end CollatzConjecture.Row314TerminalTranscript
