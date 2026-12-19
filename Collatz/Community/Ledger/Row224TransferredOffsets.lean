import Collatz.Community.Ledger.Row224PaidCofactorClasses

import Collatz.Community.Ledger.Row224OffsetCoverage19A

import Collatz.Community.Ledger.Row224OffsetCoverage19B

import Collatz.Community.Ledger.Row224OffsetCoverage19C

import Collatz.Community.Ledger.Row224OffsetCoverage19D

import Collatz.Community.Ledger.Row224OffsetCoverage21A


/-! The exact original-rank residual after adding the transferred walks to the
published cofactor payments at heights 19 and 21. -/
namespace CollatzConjecture.Row224TransferredOffsets
open Function TriplingNineStackedThree Row224CutIntegration Row224OffsetWalks
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000


/-- The same affine Bottom helper on a chart with parent base b,
source clock s and starting ternary exponent e. -/
def sharedGate (b s e : ℕ) : ℕ × ℕ × ℕ := ((3*b-140)/16, s-4, e+1)

private def primaryOdd : Cell :=
  ⟨24, 0, 112935349, false, [], [(53349755384818,27,12), (1126617087979,4,23),
    sharedGate (20+2^21*112935349) 45 2, (126458679430603,33,9)]⟩

/-- One proof handles every odd q in n=37437877+75497472*q. -/
theorem primary_odd_callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (odd_class : n % 150994944 = 112935349)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  primaryOdd.sound hp 19 (by decide +kernel) k n height odd_class below

private def transferExample : Cell :=
  ⟨35, 0, 253955134951, false, [], [(2130330076691038219,58,2),
    sharedGate (20+2^23*253955134951) 58 2]⟩

/-- A two-helper height-21 walk using the identical sharedGate formula. -/
theorem shared_gate_callback21 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n)
    (class_mem : n % 309237645312 = 253955134951)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  transferExample.sound hp 21 (by decide +kernel) k n height class_mem below


def rows19 : List Row := Row224OffsetCoverage19A.rows ++ Row224OffsetCoverage19B.rows ++ Row224OffsetCoverage19C.rows ++ Row224OffsetCoverage19D.rows

private theorem verified19 : rows19.all (Row.check 19 23) = true := by
  simp only [rows19, List.all_append, Row224OffsetCoverage19A.rows_ok, Row224OffsetCoverage19B.rows_ok, Row224OffsetCoverage19C.rows_ok, Row224OffsetCoverage19D.rows_ok, Bool.and_self]

def paid19 (n : ℕ) : Bool :=
  Row224PaidCofactorClasses.paid19 n || rows19.any (Row.paid 23 n)

theorem pay19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k n : ℕ)
    (hh : 56+72*k = 2^19*n) (paid : paid19 n = true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp only [paid19, Bool.or_eq_true] at paid
  rcases paid with old | fresh
  · exact Row224PaidCofactorClasses.pay19 hp k n hh old below
  · obtain ⟨row, mem, h⟩ := List.any_eq_true.mp fresh
    exact row.sound hp 19 23 (List.all_eq_true.mp verified19 row mem) k n hh h below

def complete19 : List ℕ := (rows19.filter Row.complete).map Row.root

theorem complete19_callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (hh : 56+72*k = 2^19*n) (member : n % 75497472 ∈ complete19)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  obtain ⟨row, selected, root⟩ := List.mem_map.mp member
  obtain ⟨mem, full⟩ := List.mem_filter.mp selected
  apply row.sound hp 19 23 (List.all_eq_true.mp verified19 row mem) k n hh _ below
  simp only [Row.paid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨root.symm, Or.inl full⟩

def rows21 : List Row := Row224OffsetCoverage21A.rows

private theorem verified21 : rows21.all (Row.check 21 30) = true := by
  exact Row224OffsetCoverage21A.rows_ok

def paid21 (n : ℕ) : Bool :=
  Row224PaidCofactorClasses.paid21 n || rows21.any (Row.paid 30 n)

theorem pay21 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k n : ℕ)
    (hh : 56+72*k = 2^21*n) (paid : paid21 n = true)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp only [paid21, Bool.or_eq_true] at paid
  rcases paid with old | fresh
  · exact Row224PaidCofactorClasses.pay21 hp k n hh old below
  · obtain ⟨row, mem, h⟩ := List.any_eq_true.mp fresh
    exact row.sound hp 21 30 (List.all_eq_true.mp verified21 row mem) k n hh h below

def complete21 : List ℕ := (rows21.filter Row.complete).map Row.root

theorem complete21_callback {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (hh : 56+72*k = 2^21*n) (member : n % 9663676416 ∈ complete21)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  obtain ⟨row, selected, root⟩ := List.mem_map.mp member
  obtain ⟨mem, full⟩ := List.mem_filter.mp selected
  apply row.sound hp 21 30 (List.all_eq_true.mp verified21 row mem) k n hh _ below
  simp only [Row.paid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨root.symm, Or.inl full⟩

theorem completed_counts :
    complete19.length = 80 ∧ complete21.length = 33 ∧
    complete19.Nodup ∧ complete21.Nodup := by decide +kernel

private def priorGap19Check (w : ℕ × ℕ) : Bool :=
  decide (w.2 % 75497472 = w.1) &&
    decide (Row224PaidCofactorClasses.paid19 w.2 = false)

private def priorGap19Batch0 : List (ℕ × ℕ) := [(154549, 226646965), (3251125, 456235957), (3388213, 3249779509), (3609397, 305599285)]

private theorem priorGap19Batch0_ok : priorGap19Batch0.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch1 : List (ℕ × ℕ) := [(7379029, 1215338581), (8549173, 688026421), (9138997, 2123068213), (9591733, 311581621)]

private theorem priorGap19Batch1_ok : priorGap19Batch1.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch2 : List (ℕ × ℕ) := [(11485621, 2578399669), (12972853, 692450101), (13562677, 995029813), (14226229, 542708533)]

private theorem priorGap19Batch2_ok : priorGap19Batch2.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch3 : List (ℕ × ℕ) := [(14900149, 996367285), (15840757, 1072805365), (18585685, 3340474453), (19618741, 2058050485)]

private theorem priorGap19Batch3_ok : priorGap19Batch3.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch4 : List (ℕ × ℕ) := [(20861749, 1455313717), (21732949, 248225365), (22483765, 701961013), (22852405, 1457304373)]

private theorem priorGap19Batch4_ok : priorGap19Batch4.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch5 : List (ℕ × ℕ) := [(22926133, 928895797), (23747509, 99244981), (24621877, 553104181), (25359157, 2290283317)]

private theorem priorGap19Batch5_ok : priorGap19Batch5.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch6 : List (ℕ × ℕ) := [(26391349, 1460843317), (26566741, 328556629), (26844085, 328833973), (27718453, 103215925)]

private theorem priorGap19Batch6_ok : priorGap19Batch6.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch7 : List (ℕ × ℕ) := [(28000693, 1311457717), (29414197, 1765856053), (31257397, 106754869), (33837877, 864310069)]

private theorem priorGap19Batch7_ok : priorGap19Batch7.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch8 : List (ℕ × ℕ) := [(34216885, 34216885), (34722613, 412209973), (34796341, 1695740725), (36784693, 1622231605)]

private theorem priorGap19Batch8_ok : priorGap19Batch8.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch9 : List (ℕ × ℕ) := [(37155637, 3132551989), (37437877, 10682581429), (39736117, 1172198197), (40694581, 644674357)]

private theorem priorGap19Batch9_ok : priorGap19Batch9.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch10 : List (ℕ × ℕ) := [(41358133, 192353077), (42031585, 1023498721), (43938613, 43938613), (44065333, 346055221)]

private theorem priorGap19Batch10_ok : priorGap19Batch10.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch11 : List (ℕ × ℕ) := [(44823349, 2083255093), (45570997, 649550773), (45718453, 272210869), (45855541, 3971724085)]

private theorem priorGap19Batch11_ok : priorGap19Batch11.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch12 : List (ℕ × ℕ) := [(46297909, 801272629), (46887733, 1103852341), (46897237, 650877013), (47477557, 47477557)]

private theorem priorGap19Batch12_ok : priorGap19Batch12.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch13 : List (ℕ × ℕ) := [(47772469, 425259829), (47930293, 1406884789), (48288565, 123786037), (48583477, 954553141)]

private theorem priorGap19Batch13_ok : priorGap19Batch13.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch14 : List (ℕ × ℕ) := [(49791457, 1408745953), (50721589, 352711477), (52933429, 128430901), (53080885, 2242507573)]

private theorem priorGap19Batch14_ok : priorGap19Batch14.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch15 : List (ℕ × ℕ) := [(53154613, 1714098997), (53502517, 1110467125), (54564949, 507549781), (55007029, 130504501)]

private theorem priorGap19Batch15_ok : priorGap19Batch15.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch16 : List (ℕ × ℕ) := [(56693557, 1944130357), (57367477, 585849781), (58610485, 889082677), (60588469, 1268548021)]

private theorem priorGap19Batch16_ok : priorGap19Batch16.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch17 : List (ℕ × ℕ) := [(60601141, 664580917), (60748597, 60748597), (62210485, 515195317), (63107893, 138605365)]

private theorem priorGap19Batch17_ok : priorGap19Batch17.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch18 : List (ℕ × ℕ) := [(63623989, 1422578485), (65467189, 442954549), (65749429, 292241845), (71586613, 524571445)]

private theorem priorGap19Batch18_ok : priorGap19Batch18.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Batch19 : List (ℕ × ℕ) := [(71965621, 1053432757), (72176437, 827151157), (72471349, 298963765), (75494197, 377484085)]

private theorem priorGap19Batch19_ok : priorGap19Batch19.all priorGap19Check = true := by
  decide +kernel

private def priorGap19Witnesses : List (ℕ × ℕ) := priorGap19Batch0 ++ priorGap19Batch1 ++ priorGap19Batch2 ++ priorGap19Batch3 ++ priorGap19Batch4 ++ priorGap19Batch5 ++ priorGap19Batch6 ++ priorGap19Batch7 ++ priorGap19Batch8 ++ priorGap19Batch9 ++ priorGap19Batch10 ++ priorGap19Batch11 ++ priorGap19Batch12 ++ priorGap19Batch13 ++ priorGap19Batch14 ++ priorGap19Batch15 ++ priorGap19Batch16 ++ priorGap19Batch17 ++ priorGap19Batch18 ++ priorGap19Batch19

private theorem priorGap19Roots : complete19 = priorGap19Witnesses.map Prod.fst := by
  decide +kernel

private theorem priorGap19Witnesses_ok : priorGap19Witnesses.all priorGap19Check = true := by
  simp only [priorGap19Witnesses, List.all_append, priorGap19Batch0_ok, priorGap19Batch1_ok, priorGap19Batch2_ok, priorGap19Batch3_ok, priorGap19Batch4_ok, priorGap19Batch5_ok, priorGap19Batch6_ok, priorGap19Batch7_ok, priorGap19Batch8_ok, priorGap19Batch9_ok, priorGap19Batch10_ok, priorGap19Batch11_ok, priorGap19Batch12_ok, priorGap19Batch13_ok, priorGap19Batch14_ok, priorGap19Batch15_ok, priorGap19Batch16_ok, priorGap19Batch17_ok, priorGap19Batch18_ok, priorGap19Batch19_ok, Bool.and_self]

/-- Every completed height-19 root has an explicit cofactor unpaid by the prior checker. -/
theorem complete19_had_gap (r : ℕ) (hr : r ∈ complete19) :
    ∃ n : ℕ, n % 75497472 = r ∧ Row224PaidCofactorClasses.paid19 n = false := by
  rw [priorGap19Roots] at hr
  obtain ⟨w, hw, wr⟩ := List.mem_map.mp hr
  have h := List.all_eq_true.mp priorGap19Witnesses_ok w hw
  simp only [priorGap19Check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨w.2, h.1.trans wr, h.2⟩

private def priorGap21Check (w : ℕ × ℕ) : Bool :=
  decide (w.2 % 9663676416 = w.1) &&
    decide (Row224PaidCofactorClasses.paid21 w.2 = false)

private def priorGap21Batch0 : List (ℕ × ℕ) := [(390976999, 48709359079), (692966887, 58675025383), (1445098471, 223709656039), (1491588583, 107792029159)]

private theorem priorGap21Batch0_ok : priorGap21Batch0.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch1 : List (ℕ × ℕ) := [(2275570663, 40930276327), (2464314343, 195737842663), (2699548135, 60681606631), (3106042855, 32097072103)]

private theorem priorGap21Batch1_ok : priorGap21Batch1.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch2 : List (ℕ × ℕ) := [(3485664871, 158104487527), (4060820455, 52379202535), (4766987239, 14430663655), (4795298791, 217396179943)]

private theorem priorGap21Batch2_ok : priorGap21Batch2.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch3 : List (ℕ × ℕ) := [(4920825319, 314158470631), (5068977127, 227333534695), (5268780007, 237197013991), (5521961959, 53840344039)]

private theorem priorGap21Batch3_ok : priorGap21Batch3.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch4 : List (ℕ × ℕ) := [(5786203111, 276369142759), (6263370727, 170545869799), (6323426791, 6323426791), (6607238119, 306181207015)]

private theorem priorGap21Batch4_ok : priorGap21Batch4.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch5 : List (ℕ × ℕ) := [(6880916455, 142172386279), (7013626855, 55332008935), (7027192807, 65009251303), (7211217895, 7211217895)]

private theorem priorGap21Batch5_ok : priorGap21Batch5.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch6 : List (ℕ × ℕ) := [(7786886119, 259042472935), (8015513191, 133643306599), (8113058791, 75758793703), (8221586407, 327122908135)]

private theorem priorGap21Batch6_ok : priorGap21Batch6.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch7 : List (ℕ × ℕ) := [(8308774375, 8308774375), (8317503079, 27644855911), (8499393511, 124463510503), (9450673639, 202724201959)]

private theorem priorGap21Batch7_ok : priorGap21Batch7.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Batch8 : List (ℕ × ℕ) := [(9598825447, 144890295271)]

private theorem priorGap21Batch8_ok : priorGap21Batch8.all priorGap21Check = true := by
  decide +kernel

private def priorGap21Witnesses : List (ℕ × ℕ) := priorGap21Batch0 ++ priorGap21Batch1 ++ priorGap21Batch2 ++ priorGap21Batch3 ++ priorGap21Batch4 ++ priorGap21Batch5 ++ priorGap21Batch6 ++ priorGap21Batch7 ++ priorGap21Batch8

private theorem priorGap21Roots : complete21 = priorGap21Witnesses.map Prod.fst := by
  decide +kernel

private theorem priorGap21Witnesses_ok : priorGap21Witnesses.all priorGap21Check = true := by
  simp only [priorGap21Witnesses, List.all_append, priorGap21Batch0_ok, priorGap21Batch1_ok, priorGap21Batch2_ok, priorGap21Batch3_ok, priorGap21Batch4_ok, priorGap21Batch5_ok, priorGap21Batch6_ok, priorGap21Batch7_ok, priorGap21Batch8_ok, Bool.and_self]

/-- Every completed height-21 root has an explicit cofactor unpaid by the prior checker. -/
theorem complete21_had_gap (r : ℕ) (hr : r ∈ complete21) :
    ∃ n : ℕ, n % 9663676416 = r ∧ Row224PaidCofactorClasses.paid21 n = false := by
  rw [priorGap21Roots] at hr
  obtain ⟨w, hw, wr⟩ := List.mem_map.mp hr
  have h := List.all_eq_true.mp priorGap21Witnesses_ok w hw
  simp only [priorGap21Check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨w.2, h.1.trans wr, h.2⟩


def Remaining : ℕ → Prop := ResidualAfterIntervalCuts paid19 paid21

instance : DecidablePred Remaining := fun b =>
  inferInstanceAs (Decidable (ResidualAfterIntervalCuts paid19 paid21 b))

theorem collatz_of_remaining
    (cb : ∀ b, Remaining b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n > 0, ∃ m : ℕ, collatzStep^[m] n = 1 := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
    (reachesOne_iff_shortcut x).trans
      ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
  exact collatz_of_residualAfterIntervalCuts paid19 paid21 (pay19 hp) (pay21 hp) cb

#print axioms completed_counts
#print axioms complete19_had_gap
#print axioms complete21_had_gap
#print axioms complete19_callback
#print axioms complete21_callback
#print axioms collatz_of_remaining
end CollatzConjecture.Row224TransferredOffsets
