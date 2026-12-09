import Collatz.Community.Ledger.TriplingClockElevenPriceBank
import Collatz.Community.Ledger.TriplingIntervalChargedExcept
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.TriplingClockSixOneThreeIntervalReplay
open TriplingAffinePriceBank (Rule Prices)
open TriplingIntervalChargedExcept (Form value checked avoids avoids_sound)
open private checked_sound from Collatz.Community.Ledger.TriplingIntervalChargedExcept

private def contains (r x : Form) : Bool := decide (x.1%r.2=r.1%r.2 ∧ x.2%r.2=0)

private def clockNineBand (x : Form) : ℕ :=
  if contains (4349971,17915904) x then 2
  else if [(27163,52488), (17227,26244), (46531,157464), (366931,11337408), (86995,1259712), (886339,944784), (4705939,7558272), (2654947,4251528), (172891,472392), (786835,7558272), (804691,944784), (5825683,7558272), (27683731,34012224), (5489299,8503056), (2182555,4251528), (10071955,12754584), (17771491,38263752), (6174307,38263752)].any (fun r => contains r x) then 5
  else 6

private def capCharge (defaultFee : ℕ) (caps : List (ℕ × Form)) (x : Form) : ℕ :=
  caps.foldl (fun fee c => if contains c.2 x then min fee c.1 else fee) defaultFee

private def raiseCapped (old : Rule) (m r defaultFee : ℕ) (caps : List (ℕ × Form)) : Rule :=
  ⟨old.permit, fun x => if avoids x m r then old.fee x else max (old.fee x) (capCharge defaultFee caps x)⟩

private def afterNineWeak : Rule :=
  TriplingClockTwelvePriceBank.raiseRule
    (TriplingClockTwelvePriceBank.raiseRule TriplingClockElevenPriceBank.rule 9795520512 5385623059 2)
    20266198323167232 5912132844161260 2

private def afterNineZero : Rule :=
  ⟨afterNineWeak.permit, fun x =>
    if avoids x 9216 19 then afterNineWeak.fee x else max (afterNineWeak.fee x) (clockNineBand x)⟩

private def afterEightWeak : Rule :=
  TriplingClockTwelvePriceBank.raiseRule afterNineZero 2359296 226540 2

private def afterEightThird : Rule :=
  raiseCapped afterEightWeak 4608 2323 11 [
    (1, (467731, 497664)),     (1, (1315603, 1492992)),     (1, (3932947, 4478976)),     (1, (5739283, 30233088)),
    (1, (82536211, 113246208)),     (1, (86075155, 113246208)),     (1, (107308819, 113246208)),     (1, (110847763, 113246208)),
    (1, (178751251, 452984832)),     (1, (405243667, 452984832)),     (1, (80987923, 905969664)),     (1, (208389907, 905969664)),
    (2, (228115, 442368)),     (2, (241939, 3538944)),     (2, (1126675, 3538944)),     (2, (2011411, 7077888)),
    (2, (25544467, 30233088)),     (2, (25885459, 84934656)),     (2, (73246483, 113246208)),     (2, (80324371, 113246208)),
    (2, (82508563, 254803968)),     (2, (252377875, 254803968)),     (5, (17227, 26244)),     (5, (27163, 52488)),
    (5, (46531, 157464)),     (5, (228115, 331776)),     (5, (394003, 442368)),     (5, (172891, 472392)),
    (5, (804691, 944784)),     (5, (886339, 944784)),     (5, (86995, 1259712)),     (5, (62227, 1769472)),
    (5, (2182555, 4251528)),     (5, (2654947, 4251528)),     (5, (786835, 7558272)),     (5, (4705939, 7558272)),
    (5, (5825683, 7558272)),     (5, (5489299, 8503056)),     (5, (366931, 11337408)),     (5, (10071955, 12754584)),
    (5, (27683731, 34012224)),     (5, (6174307, 38263752)),     (5, (17771491, 38263752)),     (6, (73747, 186624)),
    (6, (1540243, 3779136)),     (6, (2380051, 3779136)),     (6, (536635, 4251528)),     (6, (960787, 7077888)),
    (6, (492211243, 3099363912)),     (7, (7870123, 38263752)),     (8, (119827, 139968)),     (8, (3807019, 4251528)),
    (8, (21051667, 34012224)),     (9, (28819, 31104)),     (9, (320851, 3779136)),     (9, (586421155, 1033121304)),
    (10, (476947, 663552)),     (10, (97333435, 114791256))
  ]

private def afterEightOne : Rule :=
  raiseCapped afterEightThird 9216 550 5 [
    (1, (153766, 279936)),     (1, (143398, 1119744)),     (1, (1834534, 3538944)),     (1, (184870, 3359232)),
    (1, (1742374, 6718464)),     (1, (2424358, 3359232)),     (1, (10635814, 13436928)),     (1, (4663846, 10077696)),
    (1, (253702, 314928)),     (1, (5626918, 10077696)),     (1, (1131814, 2519424)),     (1, (8023078, 10077696)),
    (1, (575398, 629856)),     (1, (33030694, 40310784)),     (1, (3934630, 7558272)),     (1, (148726, 944784)),
    (1, (20501542, 30233088)),     (1, (3023398, 90699264)),     (1, (288694, 2834352)),     (1, (50370598, 90699264)),
    (1, (3895750, 5668704)),     (1, (11197414, 34012224)),     (1, (5327542, 8503056)),     (1, (23348134, 34012224)),
    (1, (3639142, 17006112)),     (1, (31150, 4251528)),     (1, (43853734, 51018336)),     (1, (19400734, 38263752)),
    (1, (4124386, 19131876)),     (1, (33298390, 38263752)),     (1, (149437702, 153055008)),     (1, (28107334, 38263752)),
    (1, (12116926, 38263752)),     (1, (105948190, 114791256)),     (1, (99139222, 114791256)),     (1, (58807558, 114791256)),
    (1, (1174708630, 3099363912)),     (1, (4297132270, 9298091736)),     (2, (148006, 373248)),     (2, (230950, 373248)),
    (2, (452134, 746496)),     (2, (106534, 373248)),     (2, (931366, 1119744)),     (2, (262, 17496)),
    (2, (1023526, 8957952)),     (2, (37414, 10077696)),     (2, (1530406, 10077696)),     (2, (3023398, 10077696)),
    (2, (7502374, 10077696)),     (2, (8995366, 10077696)),     (2, (9741862, 10077696)),     (2, (1157158, 10077696)),
    (2, (1903654, 10077696)),     (2, (4143142, 10077696)),     (2, (6382630, 10077696)),     (2, (4516390, 30233088)),
    (2, (5262886, 30233088)),     (2, (7502374, 30233088)),     (2, (15713830, 30233088)),     (2, (716518, 1889568)),
    (2, (12354598, 30233088)),     (2, (15340582, 30233088)),     (2, (25791526, 30233088)),     (2, (463726, 472392)),
    (2, (36550, 1417176)),     (2, (1039366, 5668704)),     (2, (351478, 1417176)),     (2, (666406, 1417176)),
    (2, (1296262, 1417176)),     (2, (2669086, 4251528)),     (2, (1708750, 4251528)),     (2, (3613870, 4251528)),
    (2, (307126, 4251528)),     (2, (2354158, 4251528)),     (2, (1251910, 4251528)),     (2, (149662, 4251528)),
    (2, (2196694, 4251528)),     (2, (1094446, 4251528)),     (2, (3141478, 4251528)),     (2, (2039230, 4251528)),
    (2, (645022, 4251528)),     (2, (1589806, 4251528)),     (2, (5818366, 12754584)),     (2, (12360934, 25509168)),
    (2, (6762646, 12754584)),     (2, (3141478, 12754584)),     (2, (7235542, 12754584)),     (2, (622054, 12754584)),
    (2, (10069894, 12754584)),     (2, (11117062, 12754584)),     (2, (1196830, 12754584)),     (2, (14458690, 19131876)),
    (2, (14926942, 38263752)),     (2, (2751922, 19131876)),     (2, (43472566, 57395628)),     (2, (59885830, 344373768)),
    (3, (457894, 839808)),     (3, (177958, 839808)),     (3, (84646, 839808)),     (3, (201286, 209952)),
    (3, (38422, 157464)),     (3, (560998, 629856)),     (3, (2324134, 2519424)),     (3, (271270, 629856)),
    (3, (567622, 1889568)),     (3, (1617382, 1889568)),     (3, (1358182, 1889568)),     (3, (1190854, 1889568)),
    (3, (987526, 1889568)),     (3, (1197478, 5668704)),     (3, (9233830, 17006112)),     (3, (4348594, 19131876)),
    (3, (15624406, 38263752)),     (3, (3721654, 19131876)),     (3, (105582070, 172186884)),     (3, (307396918, 344373768)),
    (3, (142433974, 172186884)),     (3, (1371842974, 3099363912)),     (4, (319294, 1417176)),     (4, (634222, 1417176)),
    (4, (949150, 1417176)),     (4, (452566, 1417176)),     (4, (3311110, 5668704)),     (4, (919486, 1417176)),
    (4, (1335430, 2834352)),     (4, (1018630, 1417176)),     (4, (5125510, 5668704)),     (4, (17234470, 68024448)),
    (4, (1759294, 4251528)),     (4, (3648862, 4251528)),     (4, (62584102, 68024448)),     (4, (1137646, 2125764)),
    (4, (342118, 4251528)),     (4, (3697390, 4251528)),     (4, (39909286, 68024448)),     (4, (4774150, 8503056)),
    (4, (390646, 4251528)),     (4, (3940966, 4251528)),     (4, (814510, 4251528)),     (4, (11679526, 12754584)),
    (4, (11666278, 12754584)),     (4, (9955702, 25509168)),     (4, (3176470, 12754584)),     (4, (26961814, 76527504)),
    (4, (527141494, 1033121304))
  ]

private def afterSeven : Rule :=
  raiseCapped afterEightOne 9216 3268 4 [
    (1, (2696644, 5038848)),     (1, (7993540, 42467328)),     (1, (13301956, 42467328)),     (1, (17946820, 84934656)),
    (1, (3567556, 5038848)),     (1, (29227204, 42467328)),     (1, (35162308, 45349632)),     (1, (49797316, 84934656)),
    (1, (189028, 5668704)),     (1, (60414148, 84934656)),     (1, (100227268, 339738624)),     (1, (185161924, 339738624)),
    (1, (270096580, 339738624)),     (1, (2813428, 25509168)),     (1, (40814740, 76527504)),     (1, (1075444660, 2066242608)),
    (2, (21700, 248832)),     (2, (108100, 279936)),     (2, (4076740, 5308416)),     (2, (1785124, 2834352)),
    (2, (5564260, 8503056)),     (2, (360154612, 2066242608)),     (3, (53956, 186624)),     (3, (491716, 14155776)),
    (3, (235252, 314928)),     (3, (381988, 944784)),     (3, (2203876, 12754584)),     (3, (208641988, 1224440064)),
    (3, (70683220, 76527504)),     (3, (349905844, 688747536))
  ]

def referenceRule : Rule :=
  raiseCapped afterSeven 512 384 152 [
    (16, (39808, 373248)),     (16, (81280, 373248)),     (16, (122752, 373248)),     (16, (233344, 373248)),
    (16, (260992, 373248)),     (16, (578944, 1119744)),     (16, (2873728, 3359232)),     (25, (7552, 373248)),
    (75, (21376, 41472)),     (134, (7085440, 17915904)),     (134, (13803904, 35831808)),     (134, (18282880, 35831808)),
    (134, (31719808, 71663616)),     (134, (36198784, 71663616)),     (134, (40677760, 71663616)),     (134, (58593664, 573308928)),
    (134, (130257280, 143327232)),     (134, (918557056, 1146617856))
  ]

/-- R6's published affine fees, restricted to gates off the proposed new class. -/
def replayRule : Rule :=
  ⟨fun x => referenceRule.permit x && avoids x 2304 1702, referenceRule.fee⟩

theorem prices_after_amendment {U V : ℕ → ℕ} (prior : Prices referenceRule U)
    (off : ∀ n, n%2304 ≠ 1702 → V n = U n) : Prices replayRule V := by
  intro x k valid
  obtain ⟨permit, avoiding⟩ := Bool.and_eq_true_iff.mp valid
  change V (value x k) ≤ replayRule.fee x * value x k
  rw [off _ (avoids_sound avoiding k)]
  exact prior x k permit

private def digits (w : String) : List ℕ := w.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def affordable (a s : ℕ) (x : Form) : Bool :=
  replayRule.permit x && decide (replayRule.fee x*x.1 < 36*a+19 ∧ replayRule.fee x*x.2 ≤ 36*s)

def validWord (a s : ℕ) (w : String) : Bool :=
  checked (affordable a s) a s (digits w)

theorem word_sound {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices replayRule V) {B a s : ℕ} {w : String} (k : ℕ)
    (pass : validWord a s w = true) (below : TriplingAgreementBelowWith V P B)
    (budget : 36*(a+s*k)+19 ≤ V B) :
    ∃ y, 0 < y ∧ y < a+s*k ∧ (P (a+s*k) ↔ P y) := by
  apply checked_sound hp _ pass
  intro c pos adm paid
  obtain ⟨allowed, bounds⟩ := Bool.and_eq_true_iff.mp paid
  have bound : replayRule.fee c*c.1 < 36*a+19 ∧ replayRule.fee c*c.2 ≤ 36*s :=
    of_decide_eq_true bounds
  apply below _ pos adm ((prices c k allowed).trans_lt ?_)
  change replayRule.fee c * (c.1+c.2*k) < V B
  nlinarith only [bound.1,Nat.mul_le_mul_right k bound.2,budget]

structure Branch where
  residue : ℕ
  modulus : ℕ
  word : String

structure Repair where
  sectionNumber : ℕ
  seed : ℕ
  stride : ℕ
  branches : List Branch

private def period (row : Repair) : ℕ :=
  row.branches.foldr (fun branch period => branch.modulus.lcm period) 1

private theorem dvd_period {row : Repair} {branch : Branch} (mem : branch ∈ row.branches) :
    branch.modulus ∣ period row := by
  rcases row with ⟨sectionNumber,seed,stride,branches⟩
  unfold period
  induction branches with
  | nil => simp at mem
  | cons b bs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.dvd_lcm_left ..
    · exact (ih tail).trans (Nat.dvd_lcm_right ..)

def validRepair (row : Repair) : Bool :=
  decide (0 < period row) &&
    ((List.range (period row)).all fun r =>
      row.branches.any fun leaf => r%leaf.modulus == leaf.residue) &&
    (row.branches.all fun leaf =>
      validWord (row.seed+row.stride*leaf.residue) (row.stride*leaf.modulus) leaf.word)

theorem repair_sound {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices replayRule V) {B : ℕ} (below : TriplingAgreementBelowWith V P B)
    (row : Repair) (valid : validRepair row = true) (k : ℕ) (budget : 36*(row.seed+row.stride*k)+19≤V B) :
    ∃ y, 0 < y ∧ y < row.seed+row.stride*k ∧ (P (row.seed+row.stride*k) ↔ P y) := by
  unfold validRepair at valid
  obtain ⟨head, all⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨positive, cover⟩ := Bool.and_eq_true_iff.mp head
  have within := List.mem_range.mpr (Nat.mod_lt k (of_decide_eq_true positive))
  obtain ⟨leaf, mem, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp cover _ within)
  have chosen := beq_iff_eq.mp eq
  rw [Nat.mod_mod_of_dvd _ (dvd_period mem)] at chosen
  have form : row.seed+row.stride*k =
      (row.seed+row.stride*leaf.residue)+(row.stride*leaf.modulus)*(k/leaf.modulus) := by
    have e := Nat.mod_add_div k leaf.modulus
    rw [chosen] at e
    calc
      _ = row.seed+row.stride*(leaf.residue + leaf.modulus*(k/leaf.modulus)) :=
        congrArg (fun n => row.seed+row.stride*n) e.symm
      _ = _ := by ring
  rw [form] at budget ⊢
  exact word_sound hp prices _ (List.all_eq_true.mp all _ mem) below budget

#print axioms prices_after_amendment
#print axioms repair_sound
end CollatzConjecture.TriplingClockSixOneThreeIntervalReplay
