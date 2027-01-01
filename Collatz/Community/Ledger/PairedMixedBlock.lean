import Collatz.Community.Ledger.PairedSignedBlock
import Collatz.Community.Ledger.PairedTernaryVisits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A kernel check of 610 distinct ternary classes, crossed with
fixed signed phase sets on common height lifts. -/

namespace CollatzConjecture.PairedUpgrade
open PairedInitialClocks PairedSuffix SuffixThree OneFamilyComponentMinimum

/-- On the ray indexed by r modulo 19683 a certificate checks a proposed
visitor C+D*k against A+S*(r+19683*k). Both the constant term and
the coefficient after the two indicated numbers of steps must agree. -/
def ray (A S r i j C D : ℕ) : Bool :=
  let x := A+S*r
  let B := S*19683
  let u := run i x
  let v := run j C
  decide (0 < C) && decide (C < x) && decide (D ≤ B) &&
    (B%2^i == 0) && (D%2^j == 0) &&
    (u.1 == v.1) && (3^u.2*(B/2^i) == 3^v.2*(D/2^j))

private theorem along {i B : ℕ} (x z : ℕ) (dv : B%2^i=0) :
    shortcutStep^[i] (x+B*z) =
      3^(run i x).2*(B/2^i)*z + (run i x).1 := by
  have rep : x+B*z = 2^i*(B/2^i*z)+x := by
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero dv),add_comm]
  rw [rep,affine,(run_spec i x).2.1,← mul_assoc,(run_spec i x).1]

theorem remove_ray {A S r i j C D q : ℕ} (ok : ray A S r i j C D = true)
    (res : q%19683=r) : ¬ComponentMin (A+S*q) := by
  simp only [ray,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨pc,lc⟩,ld⟩,ds⟩,dd⟩,meet⟩,slope⟩ := ok
  let z := q/19683
  have eq : A+S*q=A+S*r+(S*19683)*z := by
    rw [add_assoc, mul_assoc,← mul_add, ← res]
    unfold z
    rw [Nat.mod_add_div]
  rw [eq]
  have h := Nat.mul_le_mul_right z ld
  intro least
  apply (least (C+D*z) (by omega) ⟨i,j,?_⟩).not_gt (by omega)
  rw [along _ _ ds,along _ _ dd,slope,meet]

/-- The low 15 bits give the residue. Bit 15 selects the source, the next
two 6-bit fields give the clocks and two 42-bit fields specify C and D. -/
def test (r w : ℕ) : Bool :=
  let i := w/65536%64
  let j := w/4194304%64
  let C := w/268435456%4398046511104
  let D := w/1180591620717411303424
  if w/32768%2=0 then ray 394983 14155776 r i j C D
  else ray 3374331 120932352 r i j C D

open Finset

/-- Check the two lists together in increasing order. The shared residue
19312 is stored on the first side. The second witness there is dual_hit. -/
def decode : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,p,_,_ => decide (p=0)
  | n+1,p,lo,x =>
    let w := x%5192296858534827628530496329220096
    let r := w%32768
    let b := w/32768%2
    decide (lo ≤ r ∧ r<19683 ∧ b ≤ p ∧ (b=0 ∨ r≠19312)) && test r w &&
      decode n (p-b) (r+1) (x/5192296858534827628530496329220096)

def Hit (arm : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ q : ℕ, q%19683=r → ¬ComponentMin (arm q)

private theorem decode_ok {n p lo x : ℕ} (ok : decode n p lo x = true) :
    ∃ a b : Finset ℕ, a.card+b.card=n ∧ b.card=p ∧ Disjoint a b ∧
      (∀ r ∈ a, lo ≤ r ∧ r<19683 ∧ Hit t r) ∧
      (∀ r ∈ b, lo ≤ r ∧ r<19683 ∧ r≠19312 ∧ Hit m r) := by
  induction n generalizing p lo x with
  | zero =>
    simp only [decode,decide_eq_true_eq] at ok
    subst p
    exact ⟨∅,∅,by simp⟩
  | succ n ih =>
    rw [decode] at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    let w := x%5192296858534827628530496329220096
    let r := w%32768
    obtain ⟨⟨⟨l,h,bp,special⟩,check⟩,rest⟩ := ok
    obtain ⟨a,b,tot,cb,disj,ha,hb⟩ := ih rest
    change b.card = p-w/32768%2 at cb
    change lo ≤ r at l
    change w/32768%2 ≤ p at bp
    change w/32768%2=0 ∨ r≠19312 at special
    have oa : r ∉ a := fun u => (Nat.lt_irrefl r) (ha r u).1
    have ob : r ∉ b := fun u => (Nat.lt_irrefl r) (hb r u).1
    have left (i : ℕ) (hi : i ∈ a) : lo ≤ i ∧ i<19683 ∧ Hit t i :=
      ⟨l.trans (Nat.le_of_succ_le (ha i hi).1), (ha i hi).2⟩
    have right (i : ℕ) (hi : i ∈ b) : lo ≤ i ∧ i<19683 ∧ i≠19312 ∧ Hit m i :=
      ⟨l.trans (Nat.le_of_succ_le (hb i hi).1), (hb i hi).2⟩
    change test r w = true at check
    unfold test at check
    dsimp only at check
    by_cases e : w/32768%2=0
    · rw [ite_eq_left e] at check
      refine ⟨insert r a,b,by rw [card_insert_of_notMem oa];omega,by omega,
        disjoint_insert_left.mpr ⟨ob,disj⟩,?_,right⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | old
      · exact ⟨l,h,fun _ eq => remove_ray check eq⟩
      · exact left i old
    · rw [ite_eq_right e] at check
      refine ⟨a,insert r b,by rw [card_insert_of_notMem ob];omega,
        by rw [card_insert_of_notMem ob];omega,disjoint_insert_right.mpr ⟨oa,disj⟩,left,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | old
      · exact ⟨l,h,special.resolve_left e,fun _ eq => remove_ray check eq⟩
      · exact right i old

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem raw : ∃ x, decode 610 15 0 x = true := by
  exact ⟨0xf3000000003cba7dbe1f4054cdc0f3000000003c7a7dbe1f4054c8b0c0000000002fc7d4b3674814c890d800000000359c49d8674c54c550f3000000003c3a7dbe1f4054c3a0d800000000355d141def4c54bfb0f3000000003bfa7dbe1f4054be90f3000000003bba7dbe1f4054b980c0000000002f1fe53e9f5854b7c100000000003ecb348bff6054b700f3000000003b7a7dbe1f4054b470c0000000002ed09c29bf4814afd0f3000000003b3a7dbe1f4054af60d80000000034a5114ebf4c54af580000000001f30bee2bff884caf10d800000000348845a19f4c54acc0f3000000003afa7dbe1f4054aa50d800000000346b79f47f3c14aa3100000000003dff44d49f6054a7b0f3000000003aba7dbe1f4054a540f3000000003a7a7dbe1f4054a030c0000000002e33e975675854a020f3000000003a3a7dbe1f40549b20d800000000339c49d8674c5497c100000000003d245971ff60549740f30000000039fa7dbe1f40549610d800000000335d141def4c549220f30000000039ba7dbe1f40549100c0000000002d8bfa009f58548f50f300000000397a7dbe1f40548bf100000000003c60bca7fb6054889100000000003c593ed25b60548800c0000000002d3cb0ebbf58548760f300000000393a7dbe1f405486e100000000003c274d422f60548440f30000000038fa7dbe1f405481d0d80000000032a5114ebf4c5481c100000000003beeb2f41f5014800100000000003be7351e7f50147f70d800000000328845a19f4c547f30f30000000038ba7dbe1f40547cc0d800000000326b79f47f3c147ca0f300000000387a7dbe1f405477b0f300000000383a7dbe1f405472a0f30000000037fa7dbe1f40546d90d800000000319c49d8674c546a30f30000000037ba7dbe1f4054688100000000003aa3680d1b60546720d800000000315d141def4c546490f300000000377a7dbe1f4054637100000000003a71767cef60546360c0000000002bb4026e2f58546010c0000000002ba8c5adbf58545ef80000000001d18af2c9ff802c5e90f300000000373a7dbe1f40545e6100000000003a01ec104760545b01000000000039fa6e3aa760545a70f30000000036fa7dbe1f40545951000000000039cffa801b60545740f30000000036ba7dbe1f40545440d80000000030a5114ebf4c545430d800000000308845a19f4c5451a0f300000000367a7dbe1f40544f30d800000000306b79f47f3c144f10f300000000363a7dbe1f40544a20c0000000002abea959ef58544780f30000000035fa7dbe1f40544511000000000038ca9b62ef501443a0f30000000035ba7dbe1f4054400100000000003892d62c9b60543f70d8000000002f9c49d8674c543ca100000000003860e49c6f60543bb0f300000000357a7dbe1f40543af10000000000384497756760543990d8000000002f5d141def4c543700f300000000353a7dbe1f405435e0f30000000034fa7dbe1f405430d80000000001bd7616271b802c2e50f30000000034ba7dbe1f40542bc10000000000377129e867605429b10000000000374d5eebbf60542700f300000000347a7dbe1f405426b0d8000000002ea5114ebf4c5426a0d8000000002e8845a19f4c542410f300000000343a7dbe1f405421a0d8000000002e6b79f47f3c142181000000000036d4ac79ff60541df0f30000000033fa7dbe1f40541c90f30000000033ba7dbe1f4054178100000000003679f15ebf605417280000000001b357ad9bff947c1600f300000000337a7dbe1f40541271000000000036340594e7605411e0d8000000002d9c49d8674c540f10f300000000333a7dbe1f40540d60d8000000002d5d141def4c540970f30000000032fa7dbe1f40540850c000000000283923f27f481406e10000000000359788267f54240620f30000000032ba7dbe1f40540340c00000000027f33828a75853ffe0c00000000027ed99c86f5853ff50c00000000027e9dadd9f5853fef1000000000035354f359f6053fec0f300000000327a7dbe1f4053fe30f300000000323a7dbe1f4053f920d8000000002ca5114ebf4c53f910d8000000002c8845a19f4c53f680f30000000031fa7dbe1f4053f410d8000000002c6b79f47f3c13f3f0f30000000031ba7dbe1f4053ef0100000000003462b6c05b6053eef100000000003461e1a89f5013eee10000000000345a63d2ff6053ee5100000000003421c984ef6053ea10f300000000317a7dbe1f4053e9f0c00000000026fddf14675853e751000000000033f0ad0c7f6053e660f300000000313a7dbe1f4053e4e0d8000000002b9c49d8674c53e180f30000000030fa7dbe1f4053dfd0c00000000026a538b47f5853de70d8000000002b5d141def4c53dbe0f30000000030ba7dbe1f4053dac0c000000000264e71c9ff4c23d5c0f300000000307a7dbe1f4053d5b0f300000000303a7dbe1f4053d0a0c0000000002606a68abf5853ce91000000000032acdffb1b6053ce10f3000000002ffa7dbe1f4053cb90d8000000002aa5114ebf4c53cb8100000000003289ea162f5013cb70d8000000002a8845a19f4c53c8f100000000003249d1f27f5013c6a0f3000000002fba7dbe1f4053c680d8000000002a6b79f47f3c13c660f3000000002f7a7dbe1f4053c17100000000003203e628a76053c160f3000000002f3a7dbe1f4053bc60f3000000002efa7dbe1f4053b750c0000000002518cb4c1f5853b6c0c00000000025114d767f5853b600d800000000299c49d8674c53b3f0f3000000002eba7dbe1f4053b240d800000000295d141def4c53ae50c00000000024ba868bff5853ad50f3000000002e7a7dbe1f4053ad31000000000030d41350ef6053aa90f3000000002e3a7dbe1f4053a8210000000000309c4e1a9b6053a660f3000000002dfa7dbe1f4053a3110000000000304e0f63676053a080c000000000242ccf82e758539f210000000000303297541b50139e70f3000000002dba7dbe1f40539e00d80000000028a5114ebf4c539df0d800000000288845a19f4c539b60f3000000002d7a7dbe1f405398f0d800000000286b79f47f3c1398d0c00000000023d42922ff48139640f3000000002d3a7dbe1f405393e0f3000000002cfa7dbe1f40538ed0c00000000023889ef8ef48138eb100000000002f56d6d9bf60538df0f3000000002cba7dbe1f405389c0d800000000279c49d8674c538660f3000000002c7a7dbe1f405384b100000000002ec381706f501382e0d800000000275d141def4c5380c0f3000000002c3a7dbe1f40537fa0f3000000002bfa7dbe1f40537a9100000000002e3d7d82e7605378d100000000002e1234b09f54237590f3000000002bba7dbe1f4053758100000000002dd3c6bc67501370e0f3000000002b7a7dbe1f40537070d80000000026a5114ebf4c53706100000000002daffbbfbf60536e30d800000000268845a19f4c536dd0f3000000002b3a7dbe1f40536b60d800000000266b79f47f3c136b40f3000000002afa7dbe1f40536650c00000000021f4b3baef58536640f3000000002aba7dbe1f4053614100000000002cdc8e32bf50135e50f3000000002a7a7dbe1f40535c30d800000000259c49d8674c5358d0f3000000002a3a7dbe1f4053572100000000002c6b59969f605355d80000000001631ede07ff884b5540d800000000255d141def4c535330f30000000029fa7dbe1f40535210f30000000029ba7dbe1f40534d00f300000000297a7dbe1f405347f0c00000000020b3d07c9f48134620c00000000020ac52a6ff58534560f300000000293a7dbe1f405342e0d80000000024a5114ebf4c5342d0d800000000248845a19f4c534040f30000000028fa7dbe1f40533dd0d800000000246b79f47f3c133db0f30000000028ba7dbe1f405338c100000000002ac553945b6053362100000000002ac47e7c9f5013361100000000002abd00a6ff60533580f300000000287a7dbe1f405333b0f300000000283a7dbe1f40532ea0c0000000001fc7d4b36748132e80d800000000239c49d8674c532b40f30000000027fa7dbe1f40532991000000000029f110ef9f60532630d800000000235d141def4c5325a0f30000000027ba7dbe1f40532480f300000000277a7dbe1f40531f70c0000000001f1fe53e9f58531db60000000000f8c33b47ff782b1cf0f300000000273a7dbe1f40531a60c0000000001ed09c29bf481315c0f30000000026fa7dbe1f40531550d80000000022a5114ebf4c531540d800000000228845a19f4c5312b0f30000000026ba7dbe1f40531040d800000000226b79f47f3c1310210000000000288e776fff70930b90f300000000267a7dbe1f40530b310000000000286682fca760530890f300000000263a7dbe1f40530620c0000000001e33e975675853061100000000002819195d2f605302c10000000000280a1db1ef605301a0f30000000025fa7dbe1f40530110d800000000219c49d8674c52fdb0f30000000025ba7dbe1f4052fc00d800000000215d141def4c52f810f300000000257a7dbe1f4052f6f100000000002768a1b51b5012f580c0000000001d8bfa009f5852f54800000000013a200d05bf802af2c0f300000000253a7dbe1f4052f1e100000000002736b024ef5012f1c1000000000026feeaee9b6052ed90c0000000001d3cb0ebbf5852ed50f30000000024fa7dbe1f4052ecd0f30000000024ba7dbe1f4052e7c0d80000000020a5114ebf4c52e7b0d800000000208845a19f4c52e520f300000000247a7dbe1f4052e2b0d800000000206b79f47f3c12e290f300000000243a7dbe1f4052dda0f30000000023fa7dbe1f4052d891000000000025b973adbf6052d520f30000000023ba7dbe1f4052d380d8000000001f9c49d8674c52d020f300000000237a7dbe1f4052ce70d8000000001f5d141def4c52ca80f300000000233a7dbe1f4052c96100000000002509d11d675012c7f0c0000000001bb4026e2f5852c600c0000000001ba8c5adbf5852c4e0f30000000022fa7dbe1f4052c451000000000024a01a56e76052c000f30000000022ba7dbe1f4052bf410000000000246d53aeff6052bc30f300000000227a7dbe1f4052ba30d8000000001ea5114ebf4c52ba20d8000000001e8845a19f4c52b791000000000024129893bf5012b560f300000000223a7dbe1f4052b520d8000000001e6b79f47f3c12b500f30000000021fa7dbe1f4052b010c0000000001abea959ef5852ad7100000000002399e621ff5422ac50f30000000021ba7dbe1f4052ab00f300000000217a7dbe1f4052a5f0d8000000001d9c49d8674c52a290f300000000213a7dbe1f4052a0e0d8000000001d5d141def4c529cf1000000000022bfcfd71b60529bf0f30000000020fa7dbe1f40529bd0f30000000020ba7dbe1f405296c1000000000022643fa41f60529510f300000000207a7dbe1f405291b100000000002202dbcafb60528dc1000000000021fa88dd9f60528d20f300000000203a7dbe1f40528ca0d8000000001ca5114ebf4c528c90d8000000001c8845a19f4c528a00f3000000001ffa7dbe1f40528790d8000000001c6b79f47f3c128770f3000000001fba7dbe1f40528280f3000000001f7a7dbe1f40527d7100000000002127f0685b50127d510000000000211f9d7aff60527cb1000000000020e7032cef54227870f3000000001f3a7dbe1f40527860d8000000001b9c49d8674c527501000000000020b5e6b47f605274c0f3000000001efa7dbe1f40527350d8000000001b5d141def4c526f6100000000002060ff3f6760526e60f3000000001eba7dbe1f40526e40c000000000183923f27f48126cd0f3000000001e7a7dbe1f40526930c00000000017f33828a7585265d0c00000000017ed99c86f58526540c00000000017e9dadd9f585264e0f3000000001e3a7dbe1f4052642100000000001fa40b334760526030f3000000001dfa7dbe1f40525f10d8000000001aa5114ebf4c525f00d8000000001a8845a19f4c525c7100000000001f69c6b5bf60525bd0f3000000001dba7dbe1f40525a00d8000000001a6b79f47f3c1259e100000000001f402812ef605258b0f3000000001d7a7dbe1f405254f0f3000000001d3a7dbe1f40524fe100000000001ec91fd0a750124fc0c00000000016fddf146758524d40f3000000001cfa7dbe1f40524ad0d800000000199c49d8674c524770f3000000001cba7dbe1f405245c0c00000000016a538b47f58524460d800000000195d141def4c5241d0f3000000001c7a7dbe1f405240b0c000000000164e71c9ff4c223bb0f3000000001c3a7dbe1f40523ba100000000001d994cf8ef501238f0f3000000001bfa7dbe1f4052369100000000001d6187c29b501234c0c0000000001606a68abf58523480f3000000001bba7dbe1f40523180d80000000018a5114ebf4c523170d800000000188845a19f4c522ee0f3000000001b7a7dbe1f40522c70d800000000186b79f47f3c122c5100000000001cc5df6bef60522910f3000000001b3a7dbe1f40522760f3000000001afa7dbe1f40522250f3000000001aba7dbe1f40521d40c0000000001518cb4c1f58521cb100000000001c1c1081bf60521c50c00000000015114d767f58521bf0d800000000179c49d8674c5219e0f3000000001a7a7dbe1f40521830d800000000175d141def4c521440c00000000014ba868bff58521340f3000000001a3a7dbe1f405213280000000000dc0341589f802a10a0f30000000019fa7dbe1f40520e10f30000000019ba7dbe1f4052090100000000001b02b72ae750120730c000000000142ccf82e758520510f300000000197a7dbe1f405203f0d80000000016a5114ebf4c5203e0d800000000168845a19f4c520150f300000000193a7dbe1f4051fee0d800000000166b79f47f3c11fec0c00000000013d42922ff4811fc30f30000000018fa7dbe1f4051f9d0f30000000018ba7dbe1f4051f4c100000000001a0c53b8fb6051f4b0c00000000013889ef8ef4811f4a80000000000cfe417afff8849f380f300000000187a7dbe1f4051efb0d800000000159c49d8674c51ec50f300000000183a7dbe1f4051eaa0d800000000155d141def4c51e6b0f30000000017fa7dbe1f4051e59100000000001930933e9f6051e430f30000000017ba7dbe1f4051e081000000000018bf5ea27f6051dbb0f300000000177a7dbe1f4051db70f300000000173a7dbe1f4051d660d80000000014a5114ebf4c51d6510000000000185d25b19f6051d450d800000000148845a19f4c51d3c0f30000000016fa7dbe1f4051d150d800000000146b79f47f3c11d130f30000000016ba7dbe1f4051cc40c00000000011f4b3baef5851cc380000000000bf2399feff8029cb40f300000000167a7dbe1f4051c731000000000017ad8321476051c721000000000017823a4eff5011c3e0f300000000163a7dbe1f4051c220d800000000139c49d8674c51bec0f30000000015fa7dbe1f4051bd1100000000001720015e1f6051bc810000000000171883887f6051bbf0d800000000135d141def4c51b920f30000000015ba7dbe1f4051b801000000000016b71faf5b6051b4a1000000000016a824041b6051b380f300000000157a7dbe1f4051b2f0f300000000153a7dbe1f4051ade0c00000000010b3d07c9f4811ac10c00000000010ac52a6ff5851ab50f30000000014fa7dbe1f4051a8d0d80000000012a5114ebf4c51a8c0d800000000128845a19f4c51a630f30000000014ba7dbe1f4051a3c0d800000000126b79f47f3c11a3a0f300000000147a7dbe1f40519eb0f300000000143a7dbe1f405199a1000000000015390e206f605197f0f30000000013fa7dbe1f40519490c0000000000fc7d4b36748119470d800000000119c49d8674c519131000000000014cf5759ef60519000f30000000013ba7dbe1f40518f80d800000000115d141def4c518b90f300000000137a7dbe1f40518a71000000000014584f17a76051871100000000001449536c67605185f0f300000000133a7dbe1f40518560c0000000000f1fe53e9f585183a6000000000078c33b47ff782982e0f30000000012fa7dbe1f40518050c0000000000ed09c29bf48117bb0f30000000012ba7dbe1f40517b40d80000000010a5114ebf4c517b30d800000000108845a19f4c5178a0f300000000127a7dbe1f40517630d800000000106b79f47f3c117611000000000013521ae2bf60517360f300000000123a7dbe1f40517120f30000000011fa7dbe1f40516c10c0000000000e33e9756758516c00f30000000011ba7dbe1f40516700d8000000000f9c49d8674c5163a10000000000127ead55bf50116380f300000000117a7dbe1f405161f0d8000000000f5d141def4c515e00f300000000113a7dbe1f40515ce0c0000000000d8bfa009f58515b30f30000000010fa7dbe1f405157d0c0000000000d3cb0ebbf58515340f30000000010ba7dbe1f405152c800000000008ce220ebff94795280f300000000107a7dbe1f40514db0d8000000000ea5114ebf4c514da10000000000113a0b2c9f60514b20d8000000000e8845a19f4c514b11000000000011328d56ff54214a90f300000000103a7dbe1f405148a0d8000000000e6b79f47f3c114880f3000000000ffa7dbe1f40514390f3000000000fba7dbe1f40513e810000000000106ef08cfb60513be0f3000000000f7a7dbe1f40513970d8000000000d9c49d8674c513610f3000000000f3a7dbe1f40513460d8000000000d5d141def4c513070f3000000000efa7dbe1f40512f50c0000000000bb4026e2f58512bf100000000000f9330129f60512b60c0000000000ba8c5adbf58512ad100000000000f85097f1b54212a50f3000000000eba7dbe1f40512a4800000000007b17458f67802927c0f3000000000e7a7dbe1f4051253100000000000f29794c1f6051237100000000000f21fb767f605122e0f3000000000e3a7dbe1f40512020d8000000000ca5114ebf4c512010d8000000000c8845a19f4c511d8100000000000ebfc2859f50111b80f3000000000dfa7dbe1f40511b10d8000000000c6b79f47f3c111af0f3000000000dba7dbe1f40511600c0000000000abea959ef58511360f3000000000d7a7dbe1f405110f100000000000e101ff54760510e50f3000000000d3a7dbe1f40510be100000000000de4d722ff50110b1100000000000dde2e651b60510a90d8000000000b9c49d8674c51088100000000000dbb38802f605107f0f3000000000cfa7dbe1f405106d100000000000d7b205c7f50110320d8000000000b5d141def4c5102e0f3000000000cba7dbe1f405101c100000000000d2638e7675420fcc0f3000000000c7a7dbe1f4050fcb0f3000000000c3a7dbe1f4050f7a0f3000000000bfa7dbe1f4050f290d8000000000aa5114ebf4c50f280d8000000000a8845a19f4c50eff0f3000000000bba7dbe1f4050ed80d8000000000a6b79f47f3c10ed6100000000000c37534b1b5010ead100000000000c2f005dbf5420ea30f3000000000b7a7dbe1f4050e87100000000000c0561baef6050e710f3000000000b3a7dbe1f4050e360f3000000000afa7dbe1f4050de5100000000000b7f5dcd676050dd00d800000000099c49d8674c50daf0f3000000000aba7dbe1f4050d94100000000000b31f42def6050d730d800000000095d141def4c50d550f3000000000a7a7dbe1f4050d430c000000000083923f27f4810d2c0f3000000000a3a7dbe1f4050cf20c00000000007f33828a75850cbc0c00000000007ed99c86f5850cb30c00000000007e9dadd9f5850cad100000000000a882543bf6050ca70f30000000009fa7dbe1f4050ca10f30000000009ba7dbe1f4050c500d80000000008a5114ebf4c50c4f0d800000000088845a19f4c50c260f300000000097a7dbe1f4050bff0d800000000086b79f47f3c10bfd1000000000009f4cfda6f6050bf6800000000004ed80fd4ef8028bd71000000000009d882b3675010bd40f300000000093a7dbe1f4050bae0f30000000008fa7dbe1f4050b5d0c00000000006fddf14675850b330f30000000008ba7dbe1f4050b0c0d800000000079c49d8674c50ad60f300000000087a7dbe1f4050abb1000000000008e14a29bf5010aab0c00000000006a538b47f5850aa51000000000008d24e7e7f6050a990d800000000075d141def4c50a7c1000000000008b45727ff8d00a750f300000000083a7dbe1f4050a6a0c000000000064e71c9ff4c20a1a0f30000000007fa7dbe1f4050a190f30000000007ba7dbe1f40509c810000000000080ddc9cbf60509ad0c0000000000606a68abf58509a70f300000000077a7dbe1f40509770d80000000006a5114ebf4c509760d800000000068845a19f4c5094d0f300000000073a7dbe1f405092610000000000079ca8009f60509250d800000000066b79f47f3c109240f30000000006fa7dbe1f40508d50f30000000006ba7dbe1f40508840f300000000067a7dbe1f40508331000000000006d18d60fb50108310c0000000000518cb4c1f585082a0c00000000005114d767f585081e0d800000000059c49d8674c507fd0f300000000063a7dbe1f40507e20d800000000055d141def4c507a30c00000000004ba868bff58507930f30000000005fa7dbe1f40507910f30000000005ba7dbe1f40507401000000000005f5cce69f50107290f300000000057a7dbe1f40506ef1000000000005c4b06e2f60506ee0c000000000042ccf82e758506b010000000000058c16201f60506aa100000000000584984a7f60506a10f300000000053a7dbe1f405069e0d80000000004a5114ebf4c5069d0d800000000048845a19f4c506740f30000000004fa7dbe1f405064d0d800000000046b79f47f3c1064b0c00000000003d42922ff48106220f30000000004ba7dbe1f40505fc0f300000000047a7dbe1f40505ab0c00000000003889ef8ef48105a90f300000000043a7dbe1f405055a100000000000472bcc947501055880000000000238894ce7f80285560d800000000039c49d8674c505240f30000000003fa7dbe1f405050910000000000040ed9a8ef60504e00d800000000035d141def4c504ca0f30000000003ba7dbe1f40504b81000000000003d714729b605049d0f300000000037a7dbe1f405046710000000000036d5dac1b605041e0f300000000033a7dbe1f40504160f30000000002fa7dbe1f40503c50d80000000002a5114ebf4c503c40d800000000028845a19f4c5039b0f30000000002ba7dbe1f40503740d800000000026b79f47f3c103720f300000000027a7dbe1f40503230c00000000001f4b3baef5850322100000000000267fe8eef60502e40f300000000023a7dbe1f40502d20f30000000001fa7dbe1f40502811000000000001fe47c86f60502650d800000000019c49d8674c5024b0f30000000001ba7dbe1f40502300d800000000015d141def4c501f11000000000001949101ef50101e60f300000000017a7dbe1f40501df10000000000017843dae760501c410000000000014cfb089f60501900f300000000013a7dbe1f405018e10000000000010e8d146760501450f30000000000fa7dbe1f405013d0c00000000000b3d07c9f48101200c00000000000ac52a6ff58501140f30000000000ba7dbe1f40500ec0d80000000000a5114ebf4c500eb0d800000000008845a19f4c500c20f300000000007a7dbe1f405009b0d800000000006b79f47f3c100990f300000000003a7dbe1f405004a100000000000017548abf605001c, by decide +kernel⟩

private theorem parts :
    ∃ a b : Finset ℕ, a.card=595 ∧ b.card=15 ∧ Disjoint a b ∧
      (∀ r ∈ a, r<19683 ∧ Hit t r) ∧ (∀ r ∈ b, r<19683 ∧ r≠19312 ∧ Hit m r) := by
  obtain ⟨x,ok⟩ := raw
  obtain ⟨a,b,sum,c,disj,ha,hb⟩ := decode_ok ok
  exact ⟨a,b,by omega,c,disj,fun r h => (ha r h).2,fun r h => (hb r h).2⟩

theorem split0 :
    ∃ a : Finset ℕ, a ⊆ range (3^9) ∧ a.card=595 ∧ ∀ r ∈ a, Hit t r := by
  obtain ⟨a,_,ca,_,_,ha,_⟩ := parts
  exact ⟨a,fun _ h => mem_range.mpr (ha _ h).1,ca,fun r h => (ha r h).2⟩

theorem split1 :
    ∃ b : Finset ℕ, b ⊆ range (3^9) ∧ b.card=16 ∧ ∀ r ∈ b, Hit m r := by
  obtain ⟨_,b,_,cb,_,_,hb⟩ := parts
  have out : 19312 ∉ b := fun h => (hb _ h).2.1 rfl
  refine ⟨insert 19312 b,insert_subset (mem_range.mpr (by decide))
    (fun _ h => mem_range.mpr (hb _ h).1),by rw [card_insert_of_notMem out,cb],?_⟩
  intro r hr
  rcases mem_insert.mp hr with rfl|h
  · intro q eq
    obtain ⟨v,pv,lt,hit⟩ := (PairedShortVisit.dual_hit eq).2
    exact fun minm => (minm v pv ⟨2,30,hit.symm⟩).not_gt lt
  · exact (hb r h).2.2

theorem ternary :
    ∃ s : Finset ℕ, s ⊆ range (3^9) ∧ s.card=610 ∧
      ∀ r ∈ s, ∀ q : ℕ, q%3^9=r → combine false (¬ComponentMin (t q)) (¬ComponentMin (m q)) := by
  obtain ⟨a,b,ca,cb,disj,ha,hb⟩ := parts
  refine ⟨a ∪ b,union_subset (fun _ h => mem_range.mpr (ha _ h).1)
    (fun _ h => mem_range.mpr (hb _ h).1),by rw [card_union_of_disjoint disj,ca,cb],?_⟩
  intro r hr q eq
  rcases mem_union.mp hr with h|h
  · exact Or.inl ((ha _ h).2 q eq)
  · exact Or.inr ((hb _ h).2.2 q eq)

#print axioms ternary
end CollatzConjecture.PairedUpgrade

namespace CollatzConjecture.PairedUpgrade

open Finset

/-- Use every lift above s and c selected lifts above each other residue. -/
lemma thicken {B J K c : ℕ} (pos : 0 < B) (P : ℕ → Prop) (s : Finset ℕ)
    (sub : s ⊆ range B) (card : s.card = K)
    (full : ∀ r ∈ s, ∀ j < J, P (r + B*j))
    (extra : ∀ r < B, ∃ z : Finset ℕ, z ⊆ range J ∧ z.card = c ∧
      ∀ j ∈ z, P (r + B*j)) :
    ∃ t : Finset ℕ, t ⊆ range (B*J) ∧ t.card = K*J + (B-K)*c ∧ ∀ i ∈ t, P i := by
  let z (r : ℕ) := if h : r < B then
      if r ∈ s then range J else (extra r h).choose
    else ∅
  have hz (r : ℕ) (hr : r ∈ range B) :
      z r ⊆ range J ∧ (z r).card = (if r ∈ s then J else c) ∧ ∀ j ∈ z r, P (r + B*j) := by
    have lt := mem_range.mp hr
    unfold z
    rw [dite_eq_left lt]
    by_cases h : r ∈ s
    · rw [ite_eq_left h, ite_eq_left h]
      exact ⟨Subset.refl _, card_range _, fun j hj => full r h j (mem_range.mp hj)⟩
    · rw [ite_eq_right h, ite_eq_right h]
      exact (extra r lt).choose_spec
  let row (r : ℕ) := (z r).image (fun j => r + B*j)
  have spec {r x : ℕ} (hr : r ∈ range B) (hx : x ∈ row r) :
      x % B = r ∧ x ∈ range (B*J) ∧ P x := by
    obtain ⟨j,hj,eq⟩ := mem_image.mp hx
    obtain ⟨d,m⟩ := (Nat.div_mod_unique pos).mpr ⟨eq,mem_range.mp hr⟩
    refine ⟨m,mem_range.mpr ?_,eq ▸ (hz r hr).2.2 j hj⟩
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul pos, d]
    exact mem_range.mp ((hz r hr).1 hj)
  have disj : (range B : Set ℕ).PairwiseDisjoint row := by
    intro r hr u hu ne
    exact disjoint_left.mpr fun _ hx hy => ne ((spec hr hx).1.symm.trans (spec hu hy).1)
  have size (r : ℕ) (hr : r ∈ range B) : (row r).card = if r ∈ s then J else c := by
    have inj : Function.Injective (fun j : ℕ => r + B*j) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel h)
    exact (card_image_of_injective _ inj).trans (hz r hr).2.1
  have good (x : ℕ) (hx : x ∈ (range B).biUnion row) : x ∈ range (B*J) ∧ P x := by
    obtain ⟨r,hr,h⟩ := mem_biUnion.mp hx
    exact (spec hr h).2
  refine ⟨(range B).biUnion row, fun x hx => (good x hx).1, ?_, fun x hx => (good x hx).2⟩
  have a : ∑ r ∈ s, (row r).card = s.card * J :=
    sum_const_nat fun r hr => (size r (sub hr)).trans (ite_eq_left hr)
  have b : ∑ r ∈ range B \ s, (row r).card = (range B \ s).card * c :=
    sum_const_nat fun r hr => (size r (mem_sdiff.mp hr).1).trans (ite_eq_right (mem_sdiff.mp hr).2)
  rw [card_biUnion disj, ← sum_sdiff sub, a, b, card_sdiff_of_subset sub, card_range, card,
    Nat.add_comm]

end CollatzConjecture.PairedUpgrade


namespace CollatzConjecture.PairedUpgrade

open Finset PairedMix PairedCollisionPrefixes PairedSuffix OneFamilyComponentMinimum

/-- At a fixed initial height, distinct quotient residues give distinct visits
along the joint period, all with the same normalized witness W. -/
theorem extra_visits {d c : ℕ} (both : Bool) (s : Finset ℕ)
    (sub : s ⊆ range (3^d)) (cnt : s.card = c)
    (rays : ∀ r ∈ s, ∀ q : ℕ, q % 3^d = r →
      combine both (¬ ComponentMin (PairedInitialClocks.t q))
        (¬ ComponentMin (PairedInitialClocks.m q)))
    (H : ℕ) (large : 16384 ≤ H) :
    ∃ z : Finset ℕ, z ⊆ range (3^d) ∧ z.card = c ∧
      ∀ j ∈ z, Exclusion both (H + 1532454764544*j) := by
  obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists H
  have visits (r : ↥s) := full_period_permutation (q := q) d eq (mem_range.mp (sub r.prop))
  obtain ⟨pick,hp⟩ := Classical.axiomOfChoice visits
  have inj : Function.Injective pick := by
    intro r u h
    obtain ⟨a,_,ea,ra⟩ := hp r
    obtain ⟨b,_,eb,rb⟩ := hp u
    rw [h] at ea
    obtain rfl : a = b := by omega
    exact Subtype.ext (ra.symm.trans rb)
  refine ⟨s.attach.image pick, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    obtain ⟨_,lt,_⟩ := hp r
    exact mem_range.mpr lt
  · rw [card_image_of_injective _ inj, card_attach, cnt]
  · intro j hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    obtain ⟨Q,_,e,rem⟩ := hp r
    exact ⟨W,Q,lo,hi,e,tested (large.trans (Nat.le_add_right H _)) lo hi e,
      rays r r.prop Q rem⟩

end CollatzConjecture.PairedUpgrade


namespace CollatzConjecture.PairedUpgrade
open Finset PairedHalf PairedInitialClocks PairedSuffix PairedShortVisit
  PairedCollisionPrefixes SuffixThree

/-- The same 1206 shifts work in every subsequent full period. -/
theorem always_right (h n : ℕ) (large : 16384 ≤ h) (lab : Label h n) :
    ∃ z : Finset ℕ, z ⊆ range 5632 ∧ z.card=1206 ∧ ∀ j ∈ z, ∀ w : ℕ,
      Side m (h+1062882*j+1532454764544*w) := by
  obtain ⟨hnOdd,_,_,W,q,v,lo,hi,eq,wn,_⟩ := lab
  have odd : (81*n)%2=1 := by omega
  have odd3 : 3^(h+v) ≡ 1 [MOD 2] := by
    simpa only [one_pow] using (show (3:ℕ) ≡ 1 [MOD 2] by decide).pow (h+v)
  have odd8 : (3^(h+v)*(81*n)%8)%2=1 := by
    have red := odd3.mul_right (81*n)
    rw [one_mul] at red
    unfold Nat.ModEq at red
    omega
  obtain ⟨z,sub,ct,keys⟩ := phase_keys (H:=h+v) odd (table (by omega) odd8)
  refine ⟨z,sub,ct,?_⟩
  intro j hj w
  obtain ⟨l,i,a,c,bi,ba,align,res,ok⟩ := keys j hj
  -- One full period adds 11·2^17 visits and preserves the signed phase.
  obtain ⟨Q,id,_⟩ := step_lift (j+1441792*w) eq
  rw [show h+1062882*(j+1441792*w) = h+1062882*j+1532454764544*w by omega] at id
  have ev : 2^(h+1062882*j+1532454764544*w+v)*n = 44486+3^13*Q := by
    rw [wn, ← mul_assoc, ← pow_add, mul_left_comm] at id
    omega
  have align' : h+1062882*j+1532454764544*w+v = 11*(l+139314069504*w)+i := by omega
  have res' : (3^(7*(l+139314069504*w)+k i+1)*(81*n))%4096=a := by
    rw [show 7*(l+139314069504*w)+k i+1 = 7*l+k i+1+(7*139314069504)*w by omega]
    have same := (repeat_m (7*l+k i+1) w).of_dvd (by decide : 4096 ∣ 2^20)
    exact Eq.trans (same.mul_right (81*n)) res
  obtain ⟨y,b,py,ty,meet⟩ :=
    signed_right (by omega) (by omega) ev bi ba align' res' ok
  have test := tested (by omega : 16384 ≤ h+1062882*j+1532454764544*w) lo hi id
  refine ⟨W,Q,lo,hi,id,test,?_⟩
  exact fun least => (least y py ⟨_,b,meet⟩).not_gt (ty.trans test.order)

end CollatzConjecture.PairedUpgrade


namespace CollatzConjecture.PairedUpgrade
open Finset PairedHalf PairedInitialClocks PairedSuffix PairedShortVisit
  PairedCollisionPrefixes SuffixThree

/-- Fix both witness sets before quantifying over the period number. -/
theorem periodic_block
    (left_row : ∀ h n, 16384 ≤ h → Label h n → (n%12=5 ∨ n%12=7) →
      ∀ j, Side t (h+1062882*j))
    (right_row : ∀ h n, 16384 ≤ h → Label h n →
      ∃ z : Finset ℕ, z ⊆ range 5632 ∧ z.card=1206 ∧ ∀ j ∈ z, ∀ w : ℕ,
        Side m (h+1062882*j+1532454764544*w))
    (either_side : ∀ {h : ℕ}, Side t h ∨ Side m h → Exclusion false h)
    (both_sides : ∀ {h : ℕ}, Side t h ∧ Side m h → Exclusion true h)
    (N : ℕ) (large : 16384 ≤ N) :
    (∃ z : Finset ℕ, z ⊆ range 1532454764544 ∧ z.card=930302350848 ∧
      ∀ r ∈ z, ∀ w : ℕ, Exclusion false (N+r+1532454764544*w)) ∧
    (∃ z : Finset ℕ, z ⊆ range 1532454764544 ∧ z.card=164074968576 ∧
      ∀ r ∈ z, ∀ w : ℕ, Exclusion true (N+r+1532454764544*w)) := by
  let R (x : ℕ) := ∀ w : ℕ, Side t (x+1532454764544*w)
  let S (x : ℕ) := ∀ w : ℕ, Side m (x+1532454764544*w)
  have small (L : ℕ) (hl : N ≤ L) :
      (∃ z : Finset ℕ, z ⊆ range 5986151424 ∧ z.card=531441*(5632+1206) ∧
        ∀ r ∈ z, R (L+r) ∨ S (L+r)) ∧
      (∃ z : Finset ℕ, z ⊆ range 5986151424 ∧ z.card=531441*1206 ∧
        ∀ r ∈ z, R (L+r) ∧ S (L+r)) := by
    have labels (r : ℕ) : ∃ n, Label (L+r) n := by
      obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists (L+r)
      exact get_label (q := q) lo hi eq
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice labels
    apply blocks (fun r => R (L+r)) (fun r => S (L+r))
      _ (filter_subset _ _) (count_labels L f hf)
    · intro r hr j _ w
      rw [show L+(r+1062882*j)+1532454764544*w =
        L+r+1062882*(j+1441792*w) by omega]
      exact left_row (L+r) (f r) (by omega) (hf r) (mem_filter.mp hr).2 _
    · intro r _
      obtain ⟨z,sub,card,hit⟩ := right_row (L+r) (f r) (by omega) (hf r)
      exact ⟨z,sub,card,fun j hj => by rw [← Nat.add_assoc]; exact hit j hj⟩
  constructor
  · apply repeat256 (fun x => ∀ w : ℕ, Exclusion false (x+1532454764544*w))
      (531441*(5632+1206)) N
    intro L hl
    obtain ⟨z,sub,card,hit⟩ := (small L hl).1
    refine ⟨z,sub,card,?_⟩
    intro r hr w
    exact either_side ((hit r hr).imp (fun l => l w) (fun s => s w))
  · apply repeat256 (fun x => ∀ w : ℕ, Exclusion true (x+1532454764544*w))
      (531441*1206) N
    intro L hl
    obtain ⟨z,sub,card,hit⟩ := (small L hl).2
    exact ⟨z,sub,card,fun r hr w => both_sides ⟨(hit r hr).1 w, (hit r hr).2 w⟩⟩

end CollatzConjecture.PairedUpgrade

namespace CollatzConjecture.PairedUpgrade
open Finset PairedSuffix SuffixThree PairedMix

/-- Combine the binary witness sets with short inverse visits on
the same heights. The selected binary sets work simultaneously for
every repetition. Only extra visits on the complement are counted. -/
theorem mixed (N : ℕ) (large : 16384 ≤ N) :
    (∃ z : Finset ℕ, z ⊆ range 30163307130519552 ∧ z.card=18678454144095744 ∧
      ∀ r ∈ z, Exclusion false (N+r)) ∧
    (∃ z : Finset ℕ, z ⊆ range 30163307130519552 ∧ z.card=3230855986277376 ∧
      ∀ r ∈ z, Exclusion true (N+r)) := by
  obtain ⟨⟨s,ss,cs,hs⟩,⟨t,st,ct,ht⟩⟩ :=
    periodic_block left_row always_right either_side both_sides N large
  rw [← show (1532454764544:ℕ)*3^9=30163307130519552 by decide,
    ← show (930302350848:ℕ)*3^9+(1532454764544-930302350848)*610=18678454144095744 by decide,
    ← show (164074968576:ℕ)*3^9+(1532454764544-164074968576)*1=3230855986277376 by decide]
  constructor
  · refine thicken (J:=3^9) (c:=610) (by decide : 0<1532454764544)
      (fun r => Exclusion false (N+r)) s ss cs ?_ ?_
    · intro r hr j _
      rw [← Nat.add_assoc]
      exact hs r hr j
    · intro r _
      obtain ⟨a,sa,ca,ha⟩ := ternary
      obtain ⟨z,sz,cz,hz⟩ := extra_visits false a sa ca ha (N+r) (by omega)
      exact ⟨z,sz,cz,fun j hj => by rw [← Nat.add_assoc]; exact hz j hj⟩
  · refine thicken (J:=3^9) (c:=1) (by decide : 0<1532454764544)
      (fun r => Exclusion true (N+r)) t st ct ?_ ?_
    · intro r hr j _
      rw [← Nat.add_assoc]
      exact ht r hr j
    · intro r _
      obtain ⟨W,q,lo,hi,eq,_⟩ := PairedCollisionPrefixes.lift_exists (N+r)
      obtain ⟨j,Q,hj,e,_,test,u,v⟩ := dual_phase (by omega : 16384 ≤ N+r) lo hi eq
      refine ⟨{j},singleton_subset_iff.mpr (mem_range.mpr hj),card_singleton _,?_⟩
      intro x hx
      obtain rfl := mem_singleton.mp hx
      rw [← Nat.add_assoc]
      exact ⟨W,Q,lo,hi,e,test,And.intro u v⟩

#print axioms periodic_block
#print axioms extra_visits
#print axioms mixed
end CollatzConjecture.PairedUpgrade

namespace CollatzConjecture.PairedCross
open Finset PairedInitialClocks PairedSuffix SuffixThree OneFamilyComponentMinimum
  PairedUpgrade PairedMix PairedCollisionPrefixes PairedHalf

theorem side_visits {d c : ℕ} (arm : ℕ → ℕ) (s : Finset ℕ)
    (sub : s ⊆ range (3^d)) (cnt : s.card = c)
    (rays : ∀ r ∈ s, ∀ q : ℕ, q % 3^d = r →
      ¬ComponentMin (arm q))
    (H : ℕ) (large : 16384 ≤ H) :
    ∃ z : Finset ℕ, z ⊆ range (3^d) ∧ z.card = c ∧
      ∀ j ∈ z, Side arm (H + 1532454764544*j) := by
  obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists H
  have visits (r : ↥s) := full_period_permutation (q := q) d eq (mem_range.mp (sub r.prop))
  obtain ⟨pick,hp⟩ := Classical.axiomOfChoice visits
  have inj : Function.Injective pick := by
    intro r u h
    obtain ⟨a,_,ea,ra⟩ := hp r
    obtain ⟨b,_,eb,rb⟩ := hp u
    rw [h] at ea
    obtain rfl : a = b := by omega
    exact Subtype.ext (ra.symm.trans rb)
  refine ⟨s.attach.image pick, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    obtain ⟨_,lt,_⟩ := hp r
    exact mem_range.mpr lt
  · rw [card_image_of_injective _ inj, card_attach, cnt]
  · intro j hj
    obtain ⟨r,_,rfl⟩ := mem_image.mp hj
    obtain ⟨Q,_,e,rem⟩ := hp r
    exact ⟨W,Q,lo,hi,e,tested (large.trans (Nat.le_add_right H _)) lo hi e,
      rays r r.prop Q rem⟩

private theorem count_rows {m n b K : ℕ} {A : Finset ℕ} {P : ℕ → Prop}
    (sub : A ⊆ range m) (f : ℕ → ℕ → ℕ)
    (bound : ∀ i < m, ∀ j < n, f i j < b)
    (inj : ∀ i < m, ∀ u < m, ∀ j < n, ∀ v < n, f i j = f u v → i = u ∧ j = v)
    (k : ℕ → ℕ) (count : ∑ i ∈ A, k i = K)
    (rows : ∀ i ∈ A, ∃ t : Finset ℕ, t ⊆ range n ∧ t.card = k i ∧ ∀ j ∈ t, P (f i j)) :
    ∃ s : Finset ℕ, s ⊆ range b ∧ s.card = K ∧ ∀ x ∈ s, P x := by
  let t (i : ℕ) := if h : i ∈ A then (rows i h).choose else ∅
  have ht (i : ℕ) (hi : i ∈ A) :
      t i ⊆ range n ∧ (t i).card = k i ∧ ∀ j ∈ t i, P (f i j) := by
    unfold t
    rw [dite_eq_left hi]
    exact (rows i hi).choose_spec
  let row (i : ℕ) := (t i).image (f i)
  have unique {i u j v : ℕ} (hi : i ∈ A) (hu : u ∈ A) (hj : j ∈ t i) (hv : v ∈ t u)
      (eq : f i j = f u v) : i = u ∧ j = v :=
    inj i (mem_range.mp (sub hi)) u (mem_range.mp (sub hu))
      j (mem_range.mp ((ht i hi).1 hj)) v (mem_range.mp ((ht u hu).1 hv)) eq
  have disj : (A : Set ℕ).PairwiseDisjoint row := by
    intro i hi u hu ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, eq⟩ := mem_image.mp hy
    exact ne (unique hi hu hj hv eq.symm).1
  have spec (x : ℕ) (hx : x ∈ A.biUnion row) : x ∈ range b ∧ P x := by
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact ⟨mem_range.mpr (bound _ (mem_range.mp (sub hi)) _ (mem_range.mp ((ht i hi).1 hj))),
      (ht i hi).2.2 j hj⟩
  refine ⟨A.biUnion row, fun x hx => (spec x hx).1, ?_, fun x hx => (spec x hx).2⟩
  rw [card_biUnion disj, ← count]
  apply sum_congr rfl
  intro i hi
  have h : Set.InjOn (f i) (t i) := fun _ hj _ hv eq => (unique hi hi hj hv eq).2
  exact (card_image_of_injOn h).trans (ht i hi).2.1


private theorem right_grid (H : ℕ) (large : 16384 ≤ H) :
    ∃ z : Finset ℕ, z ⊆ range 1441792 ∧ z.card=308736 ∧
      ∀ j ∈ z, ∀ w : ℕ, Side m (H+1062882*j+1532454764544*w) := by
  refine count_rows (n:=5632) (Subset.refl (range 256))
    (fun i j => 5632*i+j) ?_ ?_ (fun _ => 1206) ?_ ?_
  · intros
    omega
  · intros
    constructor <;> omega
  · rw [sum_const_nat (m:=1206) (fun _ _ => rfl),card_range]
  · intro i _
    let L := H+1062882*(5632*i)
    obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists L
    obtain ⟨n,lab⟩ := get_label (q:=q) lo hi eq
    obtain ⟨s,sub,c,good⟩ := always_right L n (by unfold L; omega) lab
    refine ⟨s,sub,c,?_⟩
    intro j hj w
    rw [Nat.mul_add 1062882, ← Nat.add_assoc]
    exact good j hj w

private theorem weighted {a b c : ℕ} {S : Finset ℕ} (sub : S ⊆ range c) :
    ∑ i ∈ range c, (if i ∈ S then a else b) = (c-S.card)*b+S.card*a := by
  let k (i : ℕ) := if i ∈ S then a else b
  have aa : ∑ i ∈ S, k i = S.card * a := sum_const_nat fun _ h => ite_eq_left h
  have bb : ∑ i ∈ range c \ S, k i = (range c \ S).card * b :=
    sum_const_nat fun _ h => ite_eq_right (mem_sdiff.mp h).2
  change ∑ i ∈ range c, k i = _
  rw [← sum_sdiff sub, aa, bb, card_sdiff_of_subset sub, card_range]

private theorem crossed_row (H n : ℕ) (large : 16384 ≤ H) (lab : Label H n) :
    ∃ z : Finset ℕ, z ⊆ range 28378791936 ∧
      z.card=(if n%12=5 ∨ n%12=7 then 6094979584 else 184830976) ∧
      ∀ x ∈ z, Exclusion true (H+1062882*x) := by
  obtain ⟨z,sz,cz,hz⟩ := right_grid H large
  let good := n%12=5 ∨ n%12=7
  let _ : Decidable good := by unfold good; infer_instance
  let k (j : ℕ) := if j ∈ z then (if good then 19683 else 595) else
    (if good then 16 else 1)
  refine count_rows (n:=19683) (Subset.refl (range 1441792))
    (fun j w => j + 1441792*w) ?_ ?_ k ?_ ?_
  · intros
    omega
  · intros
    constructor <;> omega
  · unfold k
    rw [weighted sz,cz]
    by_cases h : good
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left (show n%12=5 ∨ n%12=7 from h)]
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (show ¬(n%12=5 ∨ n%12=7) from h)]
  · intro j _
    have align (w : ℕ) : H+1062882*(j+1441792*w)=H+1062882*j+1532454764544*w := by omega
    have ll (h : good) (w : ℕ) : Side t (H+1062882*j+1532454764544*w) := by
      rw [← align]
      exact left_row H n large lab h _
    have lg : 16384 ≤ H+1062882*j := by omega
    unfold k
    by_cases hj : j ∈ z
    · rw [ite_eq_left hj]
      by_cases h : good
      · rw [ite_eq_left h]
        refine ⟨range 19683,Subset.refl _,card_range _,?_⟩
        intro w _
        rw [align]
        exact both_sides ⟨ll h w,hz j hj w⟩
      · rw [ite_eq_right h]
        obtain ⟨s,sub,c,ok⟩ := split0
        obtain ⟨a,sa,ca,ha⟩ := side_visits t s sub c ok _ lg
        refine ⟨a,sa,ca,?_⟩
        intro w hw
        rw [align]
        exact both_sides ⟨ha w hw,hz j hj w⟩
    · rw [ite_eq_right hj]
      by_cases h : good
      · rw [ite_eq_left h]
        obtain ⟨s,sub,c,ok⟩ := split1
        obtain ⟨a,sa,ca,ha⟩ := side_visits m s sub c ok _ lg
        refine ⟨a,sa,ca,?_⟩
        intro w hw
        rw [align]
        exact both_sides ⟨ll h w,ha w hw⟩
      · rw [ite_eq_right h]
        obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists (H+1062882*j)
        obtain ⟨w,Q,hw,e,_,test,u,v⟩ := dual_phase lg lo hi eq
        refine ⟨{w},singleton_subset_iff.mpr (mem_range.mpr hw),card_singleton _,?_⟩
        intro i hiw
        obtain rfl := mem_singleton.mp hiw
        rw [align]
        exact ⟨W,Q,lo,hi,e,test,And.intro u v⟩

/-- Count the two mixed cases as well as the two uniform cases on each lift. -/
theorem crossed (N : ℕ) (large : 16384 ≤ N) :
    ∃ z : Finset ℕ, z ⊆ range 30163307130519552 ∧ z.card=3337348803816960 ∧
      ∀ r ∈ z, Exclusion true (N+r) := by
  have labels (r : ℕ) : ∃ n, Label (N+r) n := by
    obtain ⟨W,q,lo,hi,eq,_⟩ := lift_exists (N+r)
    exact get_label (q:=q) lo hi eq
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice labels
  let a := (range 1062882).filter (fun r => f r%12=5 ∨ f r%12=7)
  have ca : a.card=531441 := count_labels N f hf
  have sa : a ⊆ range 1062882 := filter_subset _ _
  refine count_rows (n:=28378791936) (Subset.refl (range 1062882))
    (fun r j => r+1062882*j) ?_ ?_ (fun r => if r ∈ a then 6094979584 else 184830976) ?_ ?_
  · intros
    omega
  · intros
    constructor <;> omega
  · rw [weighted sa,ca]
  · intro r hr
    obtain ⟨z,sub,c,hit⟩ := crossed_row (N+r) (f r) (by omega) (hf r)
    refine ⟨z,sub,?_,fun j hj => by rw [← add_assoc]; exact hit j hj⟩
    simpa only [a,mem_filter,hr,true_and] using c

#print axioms crossed
end CollatzConjecture.PairedCross
