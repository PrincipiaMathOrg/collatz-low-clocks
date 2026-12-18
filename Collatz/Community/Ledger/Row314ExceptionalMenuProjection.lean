import Collatz.Community.Ledger.Row314ExceptionalMenuAuditB
import Collatz.Community.Ledger.Row314ExceptionalMenuAuditC
import Collatz.Community.Ledger.Row314ExceptionalOwnerExclusion

/-! Remaining exceptional Shield-slot menu forms are not `Discounted`.
Forms 2,4,6,10,14,15 of note n-e8105fc0d5: for every `w`.
Forms 7,8,9,12,13,16-22: for every `w` outside the explicit classes `openW`,
which are exactly the parameters whose terminal value lies on an escape ray
(root pullback whose physical caller is 2098 mod 2304 but in no owner phase). -/
namespace CollatzConjecture.Row314ExceptionalMenuProjection
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314EnvelopePaths (Claim)
open Row314CompFiveData
open Row314CompFiveGraph
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
open Row314ExceptionalMenuAudit
open Row314BatchPointed (Discounted)
set_option maxRecDepth 50000
set_option maxHeartbeats 28000000

theorem audit : ∀ i n, book.get i=some n → nodeCheck i n=true := by
  have assembled : Checks book :=
    (append_checks (append_checks (append_checks (append_checks part0_audit (append_checks part1_audit part2_audit)) (append_checks part3_audit (append_checks part4_audit part5_audit))) (append_checks (append_checks part6_audit (append_checks part7_audit part8_audit)) (append_checks (append_checks part9_audit part10_audit) (append_checks part11_audit part12_audit)))) (append_checks (append_checks (append_checks part13_audit (append_checks part14_audit part15_audit)) (append_checks part16_audit (append_checks part17_audit part18_audit))) (append_checks (append_checks part19_audit (append_checks part20_audit part21_audit)) (append_checks (append_checks part22_audit part23_audit) (append_checks part24_audit part25_audit)))))
  change ∀ i n, book.get i=some n → nodeCheck (0+i) n=true at assembled
  simpa only [Nat.zero_add] using assembled

theorem lift {a d u : ℕ} {r E : Ray} (inr : In r u) (dvd : E.2 ∣ d * r.2)
    (seed : In E (a + d * r.1)) : In E (a + d * u) := by
  have h1 : Nat.ModEq (d * r.2) (d * u) (d * r.1) := Nat.ModEq.mul_left' d inr
  have h2 : Nat.ModEq (d * r.2) (a + d * u) (a + d * r.1) := h1.add_left a
  exact (h2.of_dvd dvd).trans seed

theorem backward {i u c : ℕ} (term : Used i u c) {t : Ray} (memT : t ∈ targets) :
    In t c → (∃ r ∈ bad i, In r u) ∨ ∃ E ∈ escapes, In E c := by
  induction term with
  | primitive hit mem bare =>
    intro inside
    have eok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit _ _ hit)).1 _ mem
    simp only [edgeCheck,bare] at eok
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp eok t memT) with ok | ok
    · exact Or.inl (pull_sound ok inside)
    · obtain ⟨x, -, okx⟩ := List.any_eq_true.mp ok
      obtain ⟨okp, okd⟩ := Bool.and_eq_true_iff.mp (show (_ && _) = true from okx)
      obtain ⟨dvd, seed, memE⟩ := of_decide_eq_true okd
      obtain ⟨r, hr, inr⟩ := pull_sound okp inside
      rw [List.mem_singleton] at hr
      subst hr
      exact Or.inr ⟨x.2, memE, lift inr dvd seed⟩
  | via hit mem ref dep member index _ ih =>
    intro target
    rcases ih target with ⟨r,hr,pulled⟩ | escaped
    · have eok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (audit _ _ hit)).1 _ mem
      simp only [edgeCheck,ref,Row314GraphModularAvoid.edge] at eok
      split at eok
      · rename_i empty
        have z := List.isEmpty_iff.mp (List.all_eq_true.mp empty _ member)
        rw [z] at hr
        contradiction
      · simp only [dep] at eok
        have child := List.all_eq_true.mp eok _ member
        simp only [index,eq_self,true_and,ite_true] at child
        exact Or.inl (pull_sound (List.all_eq_true.mp child _ hr) pulled)
    · exact Or.inr escaped

theorem project {f : Form} {r : Ray} {u : ℕ} (ok : projects f r = true)
    (phase : In r u) (five : In (2098,2304) (value f u)) :
    ∃ p ∈ Row314ExceptionalOwnerProjection.owners, In p (value f u) := by
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  have splitValue : value f u = a + d * (u / r.2) := by
    have e : u = r.1 % r.2 + r.2 * (u / r.2) := by
      rw [← (show u % r.2 = r.1 % r.2 from phase), Nat.mod_add_div]
    change f.constant + f.slope * u = f.constant + f.slope * (r.1 % r.2) +
      f.slope * r.2 * (u / r.2)
    rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ← e]
  rw [splitValue] at five ⊢
  rcases Bool.or_eq_true_iff.mp ok with miss|contained
  · exact (disjoint_sound miss _ five).elim
  obtain ⟨p,mem,yes⟩ := List.any_eq_true.mp contained
  obtain ⟨seed,step⟩ : In p a ∧ p.2 ∣ d := of_decide_eq_true yes
  have zero : Nat.ModEq p.2 (d * (u / r.2)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left step _)
  have same : Nat.ModEq p.2 (a + d * (u / r.2)) a := by
    simpa only [Nat.add_zero] using zero.add_left a
  exact ⟨p,mem,same.trans (show Nat.ModEq p.2 a p.1 from seed)⟩

theorem physical {i u c : ℕ} {q : Claim} {t : Ray} (memT : t ∈ targets)
    (target : In t c) (term : Used i u c) (hdr : header i = some q)
    (five : In (2098,2304) (value q.form u)) :
    (∃ p ∈ Row314ExceptionalOwnerProjection.owners, In p (value q.form u)) ∨
      ∃ E ∈ escapes, In E c := by
  rcases backward term memT target with ⟨r,mem,phase⟩ | escaped
  · have checked : ownerCheck i = true := by
      cases term with
      | primitive hit _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
      | via hit _ _ _ _ _ _ => exact (Bool.and_eq_true_iff.mp (audit _ _ hit)).2
    have ok := List.all_eq_true.mp checked r mem
    simp only [hdr] at ok
    exact Or.inl (project ok phase five)
  · exact Or.inr escaped

theorem discounted_owner {c : ℕ} {t : Ray} (memT : t ∈ targets) (target : In t c)
    (discount : Discounted c) :
    (∃ b, Row314TwoFamilyIndependentPointed.Keep b ∧
      ∃ p ∈ Row314ExceptionalOwnerProjection.owners, In p b) ∨ ∃ E ∈ escapes, In E c := by
  obtain ⟨_,h,_,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := discount
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have phys : value d.form z = parent h := addr.trans (by unfold parent; omega)
  have held : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,held⟩
    · omega
    · exact held
  have idx : In (2098,2304) (value d.form z) := by
    rw [phys]
    change (82 + 288*h) % 2304 = 2098 % 2304
    omega
  rcases physical memT target used hdr idx with owned | escaped
  · refine Or.inl ⟨parent h, held, ?_⟩
    rw [← phys]
    exact owned
  · exact Or.inr escaped

theorem not_discounted {c : ℕ} {t : Ray} (memT : t ∈ targets) (target : In t c)
    (avoid : ∀ E ∈ escapes, ¬ In E c) : ¬ Discounted c := by
  intro discount
  rcases discounted_owner memT target discount with ⟨b, keep, p, mem, inside⟩ | ⟨E, mem, hit⟩
  · exact Row314ExceptionalOwnerExclusion.not_keep ⟨p, mem, inside⟩ keep
  · exact avoid E mem hit

theorem not_discounted_form2 (w : ℕ) :
    ¬ Discounted (611615331929666962 + 615585774066204672 * w) := by
  refine not_discounted (t := (611615331929666962, 615585774066204672)) (by simp [targets]) ?_ ?_
  · show (611615331929666962 + 615585774066204672 * w) % 615585774066204672 = 611615331929666962 % 615585774066204672
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => disjoint 611615331929666962 615585774066204672 E) = true := by decide +kernel
    exact disjoint_sound (List.all_eq_true.mp ok E mem) w hit

theorem not_discounted_form4 (w : ℕ) :
    ¬ Discounted (1449754860870319762 + 1459166279268040704 * w) := by
  refine not_discounted (t := (1449754860870319762, 1459166279268040704)) (by simp [targets]) ?_ ?_
  · show (1449754860870319762 + 1459166279268040704 * w) % 1459166279268040704 = 1449754860870319762 % 1459166279268040704
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => disjoint 1449754860870319762 1459166279268040704 E) = true := by decide +kernel
    exact disjoint_sound (List.all_eq_true.mp ok E mem) w hit

theorem not_discounted_form6 (w : ℕ) :
    ¬ Discounted (23196077773925153554 + 23346660468288651264 * w) := by
  refine not_discounted (t := (23196077773925153554, 23346660468288651264)) (by simp [targets]) ?_ ?_
  · show (23196077773925153554 + 23346660468288651264 * w) % 23346660468288651264 = 23196077773925153554 % 23346660468288651264
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => disjoint 23196077773925153554 23346660468288651264 E) = true := by decide +kernel
    exact disjoint_sound (List.all_eq_true.mp ok E mem) w hit

/-- Exact open scope of form 7: the 18 classes of `w` below. -/
def openW7 : List Ray :=
  [(376273,1594323), (407782,531441), (461284,1594323), (1819411,4782969), (832459,1594323), (4021237,43046721), (1586974,1594323), (1488160,1594323), (605626,1594323), (495262,531441), (482071,531441), (19537726,43046721), (127023007,129140163), (1400680,1594323), (343186,531441), (134470,177147), (5355856,14348907), (938056,14348907)]

theorem not_discounted_form7 (w : ℕ) (avoid : ∀ r ∈ openW7, ¬ In r w) :
    ¬ Discounted (3436455966507434194 + 3458764513820540928 * w) := by
  refine not_discounted (t := (3436455966507434194, 3458764513820540928)) (by simp [targets]) ?_ ?_
  · show (3436455966507434194 + 3458764513820540928 * w) % 3458764513820540928 = 3436455966507434194 % 3458764513820540928
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 3436455966507434194 3458764513820540928 E openW7) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 8: the 1 classes of `w` below. -/
def openW8 : List Ray :=
  [(2687,6561)]

theorem not_discounted_form8 (w : ℕ) (avoid : ∀ r ∈ openW8, ¬ In r w) :
    ¬ Discounted (92784311095700590354 + 93386641873154605056 * w) := by
  refine not_discounted (t := (92784311095700590354, 93386641873154605056)) (by simp [targets]) ?_ ?_
  · show (92784311095700590354 + 93386641873154605056 * w) % 93386641873154605056 = 92784311095700590354 % 93386641873154605056
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 92784311095700590354 93386641873154605056 E openW8) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 9: the 7 classes of `w` below. -/
def openW9 : List Ray :=
  [(103974,177147), (17151,59049), (4203706,4782969), (77172,177147), (22011,59049), (72312,177147), (1967,19683)]

theorem not_discounted_form9 (w : ℕ) (avoid : ∀ r ∈ openW9, ¬ In r w) :
    ¬ Discounted (61856207397133679314 + 62257761248769736704 * w) := by
  refine not_discounted (t := (61856207397133679314, 62257761248769736704)) (by simp [targets]) ?_ ?_
  · show (61856207397133679314 + 62257761248769736704 * w) % 62257761248769736704 = 61856207397133679314 % 62257761248769736704
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 61856207397133679314 62257761248769736704 E openW9) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

theorem not_discounted_form10 (w : ℕ) :
    ¬ Discounted (54983295464118894226 + 55340232221128654848 * w) := by
  refine not_discounted (t := (54983295464118894226, 55340232221128654848)) (by simp [targets]) ?_ ?_
  · show (54983295464118894226 + 55340232221128654848 * w) % 55340232221128654848 = 54983295464118894226 % 55340232221128654848
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => disjoint 54983295464118894226 55340232221128654848 E) = true := by decide +kernel
    exact disjoint_sound (List.all_eq_true.mp ok E mem) w hit

/-- Exact open scope of form 12: the 18 classes of `w` below. -/
def openW12 : List Ray :=
  [(173471,531441), (33773,177147), (435261,531441), (750189,1594323), (315823,531441), (7307594,14348907), (313636,531441), (89177,531441), (360903,531441), (133646,177147), (121156,177147), (6339094,14348907), (17268583,43046721), (520745,531441), (61284,177147), (18299,59049), (4284347,4782969), (386680,4782969)]

theorem not_discounted_form12 (w : ℕ) (avoid : ∀ r ∈ openW12, ¬ In r w) :
    ¬ Discounted (1319599091138854691026 + 1328165573307087716352 * w) := by
  refine not_discounted (t := (1319599091138854691026, 1328165573307087716352)) (by simp [targets]) ?_ ?_
  · show (1319599091138854691026 + 1328165573307087716352 * w) % 1328165573307087716352 = 1319599091138854691026 % 1328165573307087716352
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 1319599091138854691026 1328165573307087716352 E openW12) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 13: the 8 classes of `w` below. -/
def openW13 : List Ray :=
  [(7,27), (52,81), (185,243), (149,243), (7,81), (22,27), (14,81), (495,729)]

theorem not_discounted_form13 (w : ℕ) (avoid : ∀ r ∈ openW13, ¬ In r w) :
    ¬ Discounted (3958797273416558492050 + 3984496719921263149056 * w) := by
  refine not_discounted (t := (3958797273416558492050, 3984496719921263149056)) (by simp [targets]) ?_ ?_
  · show (3958797273416558492050 + 3984496719921263149056 * w) % 3984496719921263149056 = 3958797273416558492050 % 3984496719921263149056
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 3958797273416558492050 3984496719921263149056 E openW13) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

theorem not_discounted_form14 (w : ℕ) :
    ¬ Discounted (7917594546833117070994 + 7968993439842526298112 * w) := by
  refine not_discounted (t := (7917594546833117070994, 7968993439842526298112)) (by simp [targets]) ?_ ?_
  · show (7917594546833117070994 + 7968993439842526298112 * w) % 7968993439842526298112 = 7917594546833117070994 % 7968993439842526298112
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => disjoint 7917594546833117070994 7968993439842526298112 E) = true := by decide +kernel
    exact disjoint_sound (List.all_eq_true.mp ok E mem) w hit

theorem not_discounted_form15 (w : ℕ) :
    ¬ Discounted (879732727425901884562 + 885443715538058477568 * w) := by
  refine not_discounted (t := (879732727425901884562, 885443715538058477568)) (by simp [targets]) ?_ ?_
  · show (879732727425901884562 + 885443715538058477568 * w) % 885443715538058477568 = 879732727425901884562 % 885443715538058477568
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => disjoint 879732727425901884562 885443715538058477568 E) = true := by decide +kernel
    exact disjoint_sound (List.all_eq_true.mp ok E mem) w hit

/-- Exact open scope of form 16: the 24 classes of `w` below. -/
def openW16 : List Ray :=
  [(76,81), (199,729), (49,729), (4,729), (9025,19683), (469,2187), (2833,6561), (646,6561), (406,729), (34,729), (538,729), (1249,6561), (424,2187), (337,729), (418,729), (661,729), (286,729), (361,729), (892,2187), (1699,2187), (4609,6561), (94,729), (3720895,14348907), (1987,2187)]

theorem not_discounted_form16 (w : ℕ) (avoid : ∀ r ∈ openW16, ¬ In r w) :
    ¬ Discounted (879732727425902117266 + 885443715538058477568 * w) := by
  refine not_discounted (t := (879732727425902117266, 885443715538058477568)) (by simp [targets]) ?_ ?_
  · show (879732727425902117266 + 885443715538058477568 * w) % 885443715538058477568 = 879732727425902117266 % 885443715538058477568
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 879732727425902117266 885443715538058477568 E openW16) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 17: the 30 classes of `w` below. -/
def openW17 : List Ray :=
  [(527,729), (107,243), (674,729), (272,729), (44,243), (248,2187), (1706,2187), (284,2187), (1292,2187), (1913,2187), (479,729), (1415,2187), (146,243), (182,243), (605,729), (443,729), (86,729), (236,729), (686,2187), (695,729), (1049,2187), (119,729), (254,729), (350,729), (38,243), (335,2187), (41,729), (449,729), (11568416,14348907), (293,729)]

theorem not_discounted_form17 (w : ℕ) (avoid : ∀ r ∈ openW17, ¬ In r w) :
    ¬ Discounted (3518930909703607540114 + 3541774862152233910272 * w) := by
  refine not_discounted (t := (3518930909703607540114, 3541774862152233910272)) (by simp [targets]) ?_ ?_
  · show (3518930909703607540114 + 3541774862152233910272 * w) % 3541774862152233910272 = 3518930909703607540114 % 3541774862152233910272
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 3518930909703607540114 3541774862152233910272 E openW17) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 18: the 18 classes of `w` below. -/
def openW18 : List Ray :=
  [(294931,1594323), (2755291,43046721), (109684,531441), (791683,1594323), (909781,4782969), (348313,1594323), (37447462,43046721), (945364,1594323), (1459063,1594323), (365218,1594323), (479287,531441), (341743,531441), (15560914,43046721), (46563673,129140163), (26578,1594323), (319291,531441), (148168,177147), (9741532,14348907)]

theorem not_discounted_form18 (w : ℕ) (avoid : ∀ r ∈ openW18, ¬ In r w) :
    ¬ Discounted (3518930909703608469970 + 3541774862152233910272 * w) := by
  refine not_discounted (t := (3518930909703608469970, 3541774862152233910272)) (by simp [targets]) ?_ ?_
  · show (3518930909703608469970 + 3541774862152233910272 * w) % 3541774862152233910272 = 3518930909703608469970 % 3541774862152233910272
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 3518930909703608469970 3541774862152233910272 E openW18) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 19: the 22 classes of `w` below. -/
def openW19 : List Ray :=
  [(593,2187), (1565,2187), (432464,1594323), (12822905,43046721), (74120,531441), (7511,531441), (680840,1594323), (2334212,4782969), (459155,1594323), (8645630,43046721), (1554842,1594323), (1014530,1594323), (1264769,1594323), (524642,531441), (455870,531441), (40749077,43046721), (34727096,129140163), (1095449,1594323), (444644,531441), (93362,177147), (4157,6561), (9141572,14348907)]

theorem not_discounted_form19 (w : ℕ) (avoid : ∀ r ∈ openW19, ¬ In r w) :
    ¬ Discounted (7037861819407215073234 + 7083549724304467820544 * w) := by
  refine not_discounted (t := (7037861819407215073234, 7083549724304467820544)) (by simp [targets]) ?_ ?_
  · show (7037861819407215073234 + 7083549724304467820544 * w) % 7083549724304467820544 = 7037861819407215073234 % 7083549724304467820544
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 7037861819407215073234 7083549724304467820544 E openW19) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 20: the 2 classes of `w` below. -/
def openW20 : List Ray :=
  [(529396762,1162261467), (109558372,129140163)]

theorem not_discounted_form20 (w : ℕ) (avoid : ∀ r ∈ openW20, ¬ In r w) :
    ¬ Discounted (7037861819407215079954 + 7083549724304467820544 * w) := by
  refine not_discounted (t := (7037861819407215079954, 7083549724304467820544)) (by simp [targets]) ?_ ?_
  · show (7037861819407215079954 + 7083549724304467820544 * w) % 7083549724304467820544 = 7037861819407215079954 % 7083549724304467820544
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 7037861819407215079954 7083549724304467820544 E openW20) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 21: the 2 classes of `w` below. -/
def openW21 : List Ray :=
  [(2,9), (4195535,14348907)]

theorem not_discounted_form21 (w : ℕ) (avoid : ∀ r ∈ openW21, ¬ In r w) :
    ¬ Discounted (7037861819407215164818 + 7083549724304467820544 * w) := by
  refine not_discounted (t := (7037861819407215164818, 7083549724304467820544)) (by simp [targets]) ?_ ?_
  · show (7037861819407215164818 + 7083549724304467820544 * w) % 7083549724304467820544 = 7037861819407215164818 % 7083549724304467820544
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 7037861819407215164818 7083549724304467820544 E openW21) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

/-- Exact open scope of form 22: the 104 classes of `w` below. -/
def openW22 : List Ray :=
  [(164,243), (92,243), (38,243), (230,243), (20,81), (248,729), (47,729), (497,729), (152,243), (32,243), (2,243), (215,243), (197,243), (110,243), (233,243), (143,243), (83,243), (53,243), (23,243), (239,243), (545,729), (1193,2187), (1247,2187), (437,729), (815,2187), (86,2187), (1544,2187), (1172,2187), (1121,2187), (230,729), (1310,2187), (395,729), (152,729), (557,2187), (1934,2187), (1691,2187), (962,2187), (206,729), (449,729), (98,243), (179,243), (374,729), (563,729), (320,729), (239,729), (1214,2187), (566,729), (323,729), (80,729), (188,243), (26,243), (62,243), (29,243), (443,729), (713,729), (56,243), (254,729), (470,729), (365,729), (257,729), (14,729), (500,729), (719,729), (176,729), (662,729), (578,729), (674,729), (623,729), (167,729), (653,729), (410,729), (554,729), (158,243), (113,243), (89,243), (35,243), (8,243), (170,243), (116,243), (683,729), (17,729), (5,243), (68,243), (71,243), (17,243), (206,243), (119,729), (212,243), (185,243), (167,243), (86,243), (224,243), (86,729), (221,243), (14,243), (59,729), (635,2187), (2093,2187), (1364,2187), (107,243), (77,243), (125,243), (12061538,14348907), (131,243)]

theorem not_discounted_form22 (w : ℕ) (avoid : ∀ r ∈ openW22, ¬ In r w) :
    ¬ Discounted (7037861819407215174034 + 7083549724304467820544 * w) := by
  refine not_discounted (t := (7037861819407215174034, 7083549724304467820544)) (by simp [targets]) ?_ ?_
  · show (7037861819407215174034 + 7083549724304467820544 * w) % 7083549724304467820544 = 7037861819407215174034 % 7083549724304467820544
    simp [Nat.add_mul_mod_self_left]
  · intro E mem hit
    have ok : escapes.all (fun E => pull 7037861819407215174034 7083549724304467820544 E openW22) = true := by decide +kernel
    obtain ⟨r, hr, hw⟩ := pull_sound (List.all_eq_true.mp ok E mem) hit
    exact avoid r hr hw

#print axioms not_discounted
#print axioms not_discounted_form2
#print axioms not_discounted_form22
end CollatzConjecture.Row314ExceptionalMenuProjection
