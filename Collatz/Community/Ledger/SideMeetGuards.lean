import Collatz.Community.Ledger.Row314RepriceLower
import Collatz.Community.Ledger.Row314JointInteriorPaid
import Collatz.Community.Ledger.Row314CheapOneSplice
import Collatz.Community.Ledger.Row314CompSixCuts
namespace CollatzConjecture.SideMeetGuards
set_option maxRecDepth 35000
set_option maxHeartbeats 4500000

abbrev Pairs := List (ℕ × ℕ)
def check (r m : ℕ) (ps : Pairs) : Bool :=
  ps.all fun p => decide (r%Nat.gcd m p.2 ≠ p.1%Nat.gcd m p.2)

private theorem skip {h r m : ℕ} {ps : Pairs} (ph : h%m=r) (ok : check r m ps=true)
    (p : ℕ × ℕ) (mem : p∈ps) (e : h ≡ p.1 [MOD p.2]) : False := by
  have l := e.of_dvd (Nat.gcd_dvd_right m p.2)
  have md : h ≡ r [MOD m] := by unfold Nat.ModEq;rw [←ph,Nat.mod_mod]
  exact of_decide_eq_true (List.all_eq_true.mp ok p mem)
    ((md.of_dvd (Nat.gcd_dvd_left m p.2)).symm.trans l)

private theorem affine {h r m : ℕ} {ps : Pairs} (ph : h%m=r) (ok : check r m ps=true)
    (t : ℕ) (hit : ps.any (fun p => decide (h=p.1+p.2*t))=true) : False := by
  obtain ⟨p,mem,test⟩:=List.any_eq_true.mp hit
  apply skip ph ok p mem
  rw [of_decide_eq_true test]
  exact Nat.modEq_of_dvd (by simp)

private theorem periodic {h r m : ℕ} {ps : Pairs} (ph : h%m=r) (ok : check r m ps=true)
    (hit : ps.any (fun p => decide (h%p.2=p.1))=true) : False := by
  obtain ⟨p,mem,test⟩:=List.any_eq_true.mp hit
  apply skip ph ok p mem
  unfold Nat.ModEq
  rw [←of_decide_eq_true test,Nat.mod_mod]

def rulesCheap : Pairs := [(246, 486), (26, 1458), (96, 1458), (134, 1458), (152, 1458), (174, 1458), (180, 1458), (228, 1458), (262, 1458), (340, 1458), (370, 1458), (424, 1458), (436, 1458), (440, 1458), (444, 1458), (512, 1458), (518, 1458), (714, 1458), (826, 1458), (1096, 1458), (1200, 1458), (1306, 1458), (1312, 1458)]
private theorem offCheap {h r m : ℕ} (ph : h%m=r) (ok : check r m rulesCheap=true) : ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,c⟩
  apply affine ph ok t
  simp only [rulesCheap,List.any_cons,List.any_nil,Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false]
  exact c

def rulesSplice : Pairs := [(220, 1458), (7338, 13122), (12122, 39366), (19090, 39366), (22678, 39366), (38766, 39366), (3814, 118098), (22080, 118098), (26566, 118098), (34684, 118098), (56766, 118098), (61992, 118098), (69116, 118098), (70858, 118098), (79724, 118098), (98630, 118098), (99766, 118098), (100326, 118098), (2640, 354294), (53022, 354294), (62598, 354294), (63450, 354294), (72316, 354294), (72736, 354294), (81182, 354294), (90900, 354294), (154240, 354294), (180422, 354294), (181690, 354294), (181900, 354294), (190130, 354294), (190970, 354294), (237432, 354294), (250748, 354294), (279772, 354294), (285418, 354294), (322308, 354294), (25542, 1062882), (79630, 1062882), (116332, 1062882), (120014, 1062882), (140502, 1062882), (213624, 1062882), (265260, 1062882), (278128, 1062882), (304414, 1062882), (388702, 1062882), (468608, 1062882), (486048, 1062882), (494796, 1062882), (517030, 1062882), (575882, 1062882), (576784, 1062882), (602688, 1062882), (695602, 1062882), (745846, 1062882), (751862, 1062882), (844772, 1062882), (939648, 1062882), (939944, 1062882), (973780, 1062882), (1017588, 1062882), (117514, 3188646), (139408, 3188646), (251234, 3188646), (273454, 3188646), (360934, 3188646), (381436, 3188646), (432930, 3188646), (459406, 3188646), (480674, 3188646), (503146, 3188646), (507108, 3188646), (613654, 3188646), (629506, 3188646), (811456, 3188646), (1083884, 3188646), (1234386, 3188646), (1259848, 3188646), (1874338, 3188646), (2051996, 3188646), (2173116, 3188646), (2206714, 3188646), (2322730, 3188646), (2363876, 3188646), (2369154, 3188646), (2376998, 3188646), (2458944, 3188646), (2538836, 3188646), (2549734, 3188646), (2822104, 3188646), (2943000, 3188646), (3033790, 3188646), (3044276, 3188646), (3185264, 3188646), (114622, 9565938), (250236, 9565938), (335930, 9565938), (490644, 9565938), (581434, 9565938), (853804, 9565938), (1216964, 9565938), (1889218, 9565938), (1942974, 9565938), (2125668, 9565938), (2314602, 9565938), (2395466, 9565938), (2405392, 9565938), (2409372, 9565938), (2500162, 9565938), (2677762, 9565938), (2772532, 9565938), (3040922, 9565938), (3135692, 9565938), (3438882, 9565938), (3524576, 9565938), (3679290, 9565938), (3770080, 9565938), (4042450, 9565938), (4405610, 9565938), (4540746, 9565938), (4850206, 9565938), (4894478, 9565938), (5072218, 9565938), (5532550, 9565938), (6047434, 9565938), (6101634, 9565938), (6232854, 9565938), (6321724, 9565938), (6611934, 9565938), (7064766, 9565938), (7106882, 9565938), (7155556, 9565938), (7172492, 9565938), (7225288, 9565938), (7362032, 9565938), (7427926, 9565938), (7791086, 9565938), (8502960, 9565938), (8721196, 9565938), (9397020, 9565938), (3354156, 28697814), (3733842, 28697814), (6164396, 28697814), (6472818, 28697814), (9251600, 28697814), (10152952, 28697814), (13228892, 28697814), (13646414, 28697814), (15488924, 28697814), (16765076, 28697814), (19957008, 28697814), (21305590, 28697814), (22576822, 28697814), (22849192, 28697814), (23730058, 28697814), (24837838, 28697814), (25496182, 28697814), (25695484, 28697814), (25967854, 28697814), (26061190, 28697814), (1329230, 86093442), (6548796, 86093442), (6710472, 86093442), (10259638, 86093442), (11831110, 86093442), (13315046, 86093442), (15964232, 86093442), (26205508, 86093442), (32692174, 86093442), (45700544, 86093442), (48432600, 86093442), (54630952, 86093442), (56781714, 86093442), (62080086, 86093442), (67927636, 86093442)]
private theorem offSplice {h r m : ℕ} (ph : h%m=r) (ok : check r m rulesSplice=true) : ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,c⟩
  apply affine ph ok t
  simp only [rulesSplice,List.any_cons,List.any_nil,Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false]
  exact c

def rulesPart0 : Pairs := [(1202, 4608), (2738, 4608), (178, 13824), (10930, 13824), (12466, 13824), (11442, 13824), (12978, 13824), (4274, 13824), (8882, 13824), (18610, 41472), (9394, 41472), (23218, 41472), (37042, 41472), (1714, 41472), (15538, 41472), (17074, 41472), (7858, 41472), (21682, 41472), (35506, 41472), (28338, 41472), (16050, 41472), (29874, 41472), (6834, 41472), (3762, 41472), (17586, 41472), (22194, 41472), (13490, 41472), (41138, 41472), (46258, 124416), (73906, 124416), (115378, 124416), (6322, 124416), (89266, 124416), (20146, 124416), (103090, 124416)]
private theorem offPart0 {h r m : ℕ} (ph : h%m=r) (ok : check r m rulesPart0=true) : ¬Row314JointInterior.Part0 h := by
  intro c
  apply periodic ph ok
  simp only [rulesPart0,List.any_cons,List.any_nil,Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false]
  exact c

def rulesPart1 : Pairs := [(33970, 124416), (44722, 124416), (86194, 124416), (113842, 124416), (42162, 124416), (60594, 124416), (32946, 124416), (9906, 124416), (51378, 124416), (23730, 124416), (65202, 124416), (106674, 124416), (37554, 124416), (79026, 124416), (20658, 124416), (103602, 124416), (75954, 124416), (31410, 124416), (114354, 124416), (8370, 124416), (49842, 124416), (77490, 124416), (27314, 124416), (100, 41472), (9316, 41472), (23140, 41472), (2404, 41472), (30052, 41472), (34660, 41472), (19684, 41472), (33508, 41472), (10468, 41472), (31204, 41472), (12772, 41472), (26596, 41472)]
private theorem offPart1 {h r m : ℕ} (ph : h%m=r) (ok : check r m rulesPart1=true) : ¬Row314JointInterior.Part1 h := by
  intro c
  apply periodic ph ok
  simp only [rulesPart1,List.any_cons,List.any_nil,Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false]
  exact c

def rulesPart2 : Pairs := [(40420, 41472)]
private theorem offPart2 {h r m : ℕ} (ph : h%m=r) (ok : check r m rulesPart2=true) : ¬Row314JointInterior.Part2 h := by
  intro c
  apply periodic ph ok
  simp only [rulesPart2,List.any_cons,List.any_nil,Bool.or_eq_true,decide_eq_true_eq,Bool.false_eq_true,or_false]
  exact c

def clean (r m : ℕ) :=
  check r m rulesCheap=true ∧ check r m rulesSplice=true ∧ check r m rulesPart0=true ∧
  check r m rulesPart1=true ∧ check r m rulesPart2=true
instance (r m : ℕ) : Decidable (clean r m) := by unfold clean;infer_instance

def Free (h : ℕ) := h%2=0 ∧ h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧
    ¬Row314CheapOne.Cheap h ∧ ¬Row314CheapOneSplice.Splice h ∧ ¬Row314JointInterior.Interior h

theorem excluded {h r m : ℕ} (ph : h%m=r) (ok : clean r m)
    (even : h%2=0) (six : h%512≠226) : Free h := by
  obtain ⟨a,b,c,d,e⟩:=ok
  refine ⟨even,by omega,?_,offCheap ph a,offSplice ph b,?_⟩
  · rintro ⟨t,q|q|q|q|q|q⟩ <;> omega
  exact fun hit => hit.elim (offPart0 ph c) (fun z => z.elim (offPart1 ph d) (offPart2 ph e))

def safe : Pairs := [(40,162),(114,162),(800,972),(304,324),(192,324),(476,972),(36,324),(146,1728),(410,1296),(112,486),(422,486)]

theorem certified {r m : ℕ} (mem : (r,m)∈safe) : clean r m := by
  have test : safe.all (fun p => decide (clean p.1 p.2))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp test (r,m) mem)

#print axioms excluded
#print axioms certified
end CollatzConjecture.SideMeetGuards
