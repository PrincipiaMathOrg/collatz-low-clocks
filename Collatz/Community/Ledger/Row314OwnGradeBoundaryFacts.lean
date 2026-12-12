import Collatz.Community.Ledger.Row314OwnGradeReplay
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314OwnGradeBoundaryFacts

open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314FootOne (Ticket Book)
open Row314FootRank (idx)
open Row314OwnOneFullGradeTable (grade)
open Row314OwnGradeReplay (requests Boundary)
open Row314TwoFamilyIndependentOne (Used SixDonor)
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private table_ok from Collatz.Community.Ledger.Row314FootOne
open private Tree Tree.leaf Tree.node atTree catalogue sub0 sub1 sub2 sub3 sub4 sub5 sub6 sub7 sub8 sub9 sub10 sub11 sub12 sub13 sub14 sub15 sub16 sub17 sub18 sub19 sub20 sub21 sub22 sub23 sub24 sub25 sub26 from Collatz.Community.Ledger.Row314OwnGradeReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 2048

private def fiveCap (k : ℕ) : ℕ :=
  if k=0 then 1
  else if k=1 then 14913084
  else if k=2 then 889600175956794
  else if k=3 then 79600076296880744562688
  else if k=4 then 296770594144277417282009359247
  else if k=5 then 296770594144277417282009359247
  else if k=6 then 17703060410924689965215215189572362540
  else if k=7 then 88002439117507776417372623838682654205918290
  else 117336530165575478515826636762191998714283190

private def sixCap (k : ℕ) : ℕ :=
  if k=0 then 1
  else if k=1 then 14495514653
  else if k=2 then 864691192371281643
  else if k=3 then 77371258174456236381044736
  else if k=4 then 288460957907692880069299075896662
  else if k=5 then 288460957907692880069299075896662
  else if k=6 then 17207371164106832440942723915065680410887
  else if k=7 then 85538353148656175096467179217122354012364911877
  else 114051083756201964501842581907401818778372218648

private def cap (five : Bool) (k : ℕ) : ℕ :=
  if five then fiveCap k else sixCap k

private theorem cap_mono {i j : ℕ} (five : Bool) (smaller : i≤j) : cap five i ≤ cap five j := by
  cases five
  · change sixCap i ≤ sixCap j
    unfold sixCap
    split_ifs <;> omega
  · change fiveCap i ≤ fiveCap j
    unfold fiveCap
    split_ifs <;> omega

private theorem five_limit (k : ℕ) : cap true k < 2^147 := by
  change fiveCap k < 2^147
  unfold fiveCap
  split_ifs <;> decide +kernel

private theorem six_limit (k : ℕ) : cap false k < 2^157 := by
  change sixCap k < 2^157
  unfold sixCap
  split_ifs <;> decide +kernel

private def on (f : Form) (m r : ℕ) : Prop := f.constant%m=r ∧ f.slope%m=0
private instance (f : Form) (m r : ℕ) : Decidable (on f m r) := by unfold on; infer_instance

private def fits (f g : Form) (k m : ℕ) : Prop :=
  k*g.constant ≤ m*f.constant ∧ k*g.slope ≤ m*f.slope
private instance (f g : Form) (k m : ℕ) : Decidable (fits f g k m) := by unfold fits; infer_instance

private theorem fits_at {f g : Form} {k m : ℕ} (hit : fits f g k m) (t : ℕ) :
    k*value g t ≤ m*value f t := by
  unfold value
  simpa only [Nat.mul_add, ← Nat.mul_assoc] using
    (Nat.add_le_add hit.1 (Nat.mul_le_mul_right t hit.2))

private def bounds (f : Form) (level : ℕ) (r : Ticket) : Prop :=
  (on r.gate.form 576 82 ∧
    fits f r.gate.form (cap true r.degree) (cap true level) ∧
    fits f r.gate.form (cap false r.degree) (cap false level)) ∨
  (on r.gate.form 2304 2098 ∧ fits f r.gate.form 1 (cap true level)) ∨
  (on r.gate.form 4608 946 ∧ fits f r.gate.form 1 (cap false level))
private instance (f : Form) (level : ℕ) (r : Ticket) : Decidable (bounds f level r) := by
  unfold bounds
  infer_instance

private def GateFacts (b g : ℕ) : Prop :=
  (g%576=82 ∧
    cap true (grade (idx g))*g ≤ cap true (grade (idx b))*b ∧
    cap false (grade (idx g))*g ≤ cap false (grade (idx b))*b) ∨
  (g%2304=2098 ∧ g≤cap true (grade (idx b))*b) ∨
  (g%4608=946 ∧ g≤cap false (grade (idx b))*b ∧ SixDonor g)

private theorem literal {f : Form} {level clock period : ℕ} {rs : List Ticket}
    (cert : Book grade f clock level period rs) (used : Used rs)
    (ok : rs.all (fun r => decide (bounds f level r)) = true) (t : ℕ)
    (r : Ticket) (hr : r∈rs) : GateFacts (value f t) (value r.gate.form t) := by
  obtain ⟨⟨a,d⟩,st,_,good⟩ := cert
  have source : grade (idx (value f t))=level := table_ok st t (mod_val f t _ _ a d)
  unfold GateFacts
  rw [source]
  rcases of_decide_eq_true (List.all_eq_true.mp ok r hr) with h|h|h
  · obtain ⟨row,five,six⟩ := h
    have one : value r.gate.form t%576=82 := mod_val _ t _ _ row.1 row.2
    obtain ⟨_,_,_,_,range,_,_⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
    have visit : ¬Avoids r.gate.form.constant r.gate.form.slope 576 82 :=
      fun av => avoids_at av t one
    have child : grade (idx (value r.gate.form t))≤r.degree :=
      table_ok (range.resolve_left visit) t one
    exact Or.inl ⟨one,
      (Nat.mul_le_mul_right _ (cap_mono true child)).trans (fits_at five t),
      (Nat.mul_le_mul_right _ (cap_mono false child)).trans (fits_at six t)⟩
  · obtain ⟨row,small⟩ := h
    exact Or.inr (Or.inl ⟨mod_val _ t _ _ row.1 row.2, by simpa using fits_at small t⟩)
  · obtain ⟨row,small⟩ := h
    have six : value r.gate.form t%4608=946 := mod_val _ t _ _ row.1 row.2
    exact Or.inr (Or.inr ⟨six, by simpa using fits_at small t, ⟨six,rs,used,r,hr,t,rfl⟩⟩)

private noncomputable def Good {a d : ℕ} (tr : Tree a d) : Prop := by
  induction tr with
  | @leaf a d rs cs clock level period cert decreases bases =>
    exact Used rs ∧ rs.all (fun r => decide (bounds ⟨a+d*cs.length,d⟩ level r))=true
  | @node a d zero one two ih0 ih1 ih2 =>
    exact ih0 ∧ ih1 ∧ ih2

private def Complete (b : ℕ) (xs : List ℕ) := ∀ g∈xs, GateFacts b g

private theorem all_facts {a d : ℕ} (tree : Tree a d) :
    Good tree → ∀ t, Complete (a+d*t) (atTree tree t) := by
  induction tree with
  | @leaf a d rs cs clock level period cert decreases bases =>
    intro ok t
    by_cases small : t < cs.length
    · simp only [atTree,if_pos small]
      simp [Complete]
    · simp only [atTree,if_neg small]
      obtain ⟨used,fields⟩ := ok
      have sum : cs.length+(t-cs.length)=t := by omega
      have same : value (⟨a+d*cs.length,d⟩ : Form) (t-cs.length)=a+d*t := by
        change a+d*cs.length+d*(t-cs.length)=a+d*t
        rw [Nat.add_assoc,←Nat.mul_add,sum]
      intro g hit
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
      rw [← same]
      exact literal cert used fields _ r hr
  | @node a d zero one two ih0 ih1 ih2 =>
    intro cert t
    obtain ⟨g0,g1,g2⟩ := cert
    by_cases z : t%3=0
    · have same : a+d*t = a+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [atTree,if_pos z,same] using ih0 g0 (t/3)
    by_cases o : t%3=1
    · have same : a+d*t = (a+d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+1) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [atTree,if_neg z,if_pos o,same] using ih1 g1 (t/3)
    · have same : a+d*t = (a+2*d)+(3*d)*(t/3) := calc
        _ = a+d*(3*(t/3)+2) := congrArg (fun k => a+d*k) (by omega)
        _ = _ := by ring
      simpa only [atTree,if_neg z,if_neg o,same] using ih2 g2 (t/3)



private theorem q0 : Good sub0 :=
  ⟨⟨⟨.breplace243_0,by decide +kernel⟩,⟨.breplace243_81,by decide +kernel⟩,⟨⟨.breplace729_162,by decide +kernel⟩,⟨.breplace729_405,by decide +kernel⟩,⟨.breplace729_648,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_27,by decide +kernel⟩,⟨.breplace729_270,by decide +kernel⟩,⟨⟨.breplace2187_513,by decide +kernel⟩,⟨.breplace2187_1242,by decide +kernel⟩,⟨.breplace2187_1971,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_108,by decide +kernel⟩,⟨.breplace729_351,by decide +kernel⟩,⟨⟨.breplace2187_594,by decide +kernel⟩,⟨.breplace2187_1323,by decide +kernel⟩,⟨.breplace2187_2052,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_189,by decide +kernel⟩,⟨.breplace729_432,by decide +kernel⟩,⟨.breplace729_675,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_54,by decide +kernel⟩,⟨⟨.breplace729_135,by decide +kernel⟩,⟨.btickets729_378,by decide +kernel⟩,⟨.breplace729_621,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_216,by decide +kernel⟩,⟨.breplace2187_945,by decide +kernel⟩,⟨.breplace2187_1674,by decide +kernel⟩⟩,⟨.btickets729_459,by decide +kernel⟩,⟨.breplace729_702,by decide +kernel⟩⟩⟩⟩

private theorem q1 : Good sub1 :=
  ⟨⟨⟨⟨.breplace729_1,by decide +kernel⟩,⟨.breplace729_244,by decide +kernel⟩,⟨.breplace729_487,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_82,by decide +kernel⟩,⟨.breplace2187_811,by decide +kernel⟩,⟨.breplace2187_1540,by decide +kernel⟩⟩,⟨⟨.breplace2187_325,by decide +kernel⟩,⟨.breplace2187_1054,by decide +kernel⟩,⟨.breplace2187_1783,by decide +kernel⟩⟩,⟨⟨.breplace2187_568,by decide +kernel⟩,⟨.breplace2187_1297,by decide +kernel⟩,⟨.breplace2187_2026,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_163,by decide +kernel⟩,⟨.breplace729_406,by decide +kernel⟩,⟨.breplace729_649,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_28,by decide +kernel⟩,⟨.breplace729_271,by decide +kernel⟩,⟨.breplace729_514,by decide +kernel⟩⟩,⟨⟨.breplace729_109,by decide +kernel⟩,⟨.breplace729_352,by decide +kernel⟩,⟨⟨.breplace2187_595,by decide +kernel⟩,⟨.breplace2187_1324,by decide +kernel⟩,⟨.breplace2187_2053,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_190,by decide +kernel⟩,⟨.breplace729_433,by decide +kernel⟩,⟨.breplace729_676,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_55,by decide +kernel⟩,⟨.breplace729_298,by decide +kernel⟩,⟨.breplace729_541,by decide +kernel⟩⟩,⟨⟨.breplace729_136,by decide +kernel⟩,⟨.breplace729_379,by decide +kernel⟩,⟨⟨.breplace2187_622,by decide +kernel⟩,⟨.breplace2187_1351,by decide +kernel⟩,⟨.breplace2187_2080,by decide +kernel⟩⟩⟩,⟨.breplace243_217,by decide +kernel⟩⟩⟩

private theorem q2 : Good sub2 :=
  ⟨⟨⟨⟨⟨.breplace2187_2,by decide +kernel⟩,⟨.breplace2187_731,by decide +kernel⟩,⟨.breplace2187_1460,by decide +kernel⟩⟩,⟨.breplace729_245,by decide +kernel⟩,⟨.breplace729_488,by decide +kernel⟩⟩,⟨⟨.breplace729_83,by decide +kernel⟩,⟨.breplace729_326,by decide +kernel⟩,⟨.breplace729_569,by decide +kernel⟩⟩,⟨.breplace243_164,by decide +kernel⟩⟩,⟨⟨⟨.breplace729_29,by decide +kernel⟩,⟨.breplace729_272,by decide +kernel⟩,⟨.breplace729_515,by decide +kernel⟩⟩,⟨.breplace243_110,by decide +kernel⟩,⟨⟨.breplace729_191,by decide +kernel⟩,⟨.breplace729_434,by decide +kernel⟩,⟨.breplace729_677,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_56,by decide +kernel⟩,⟨.breplace729_299,by decide +kernel⟩,⟨.breplace729_542,by decide +kernel⟩⟩,⟨⟨.breplace729_137,by decide +kernel⟩,⟨.breplace729_380,by decide +kernel⟩,⟨.breplace729_623,by decide +kernel⟩⟩,⟨.breplace243_218,by decide +kernel⟩⟩⟩

private theorem q3 : Good sub3 :=
  ⟨⟨⟨⟨.breplace729_3,by decide +kernel⟩,⟨.breplace729_246,by decide +kernel⟩,⟨.breplace729_489,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_84,by decide +kernel⟩,⟨.breplace2187_813,by decide +kernel⟩,⟨.breplace2187_1542,by decide +kernel⟩⟩,⟨.breplace729_327,by decide +kernel⟩,⟨.breplace729_570,by decide +kernel⟩⟩,⟨⟨.breplace729_165,by decide +kernel⟩,⟨.breplace729_408,by decide +kernel⟩,⟨.breplace729_651,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_30,by decide +kernel⟩,⟨.breplace729_273,by decide +kernel⟩,⟨.breplace729_516,by decide +kernel⟩⟩,⟨⟨.breplace729_111,by decide +kernel⟩,⟨.breplace729_354,by decide +kernel⟩,⟨.breplace729_597,by decide +kernel⟩⟩,⟨⟨.breplace729_192,by decide +kernel⟩,⟨.breplace729_435,by decide +kernel⟩,⟨.breplace729_678,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_57,by decide +kernel⟩,⟨⟨.breplace729_138,by decide +kernel⟩,⟨.breplace729_381,by decide +kernel⟩,⟨.breplace729_624,by decide +kernel⟩⟩,⟨⟨.breplace729_219,by decide +kernel⟩,⟨.breplace729_462,by decide +kernel⟩,⟨.breplace729_705,by decide +kernel⟩⟩⟩⟩

private theorem q4 : Good sub4 :=
  ⟨⟨⟨.breplace243_4,by decide +kernel⟩,⟨⟨.breplace729_85,by decide +kernel⟩,⟨.breplace729_328,by decide +kernel⟩,⟨.breplace729_571,by decide +kernel⟩⟩,⟨.breplace243_166,by decide +kernel⟩⟩,⟨⟨.breplace243_31,by decide +kernel⟩,⟨⟨.breplace729_112,by decide +kernel⟩,⟨.breplace729_355,by decide +kernel⟩,⟨.breplace729_598,by decide +kernel⟩⟩,⟨⟨.breplace729_193,by decide +kernel⟩,⟨.breplace729_436,by decide +kernel⟩,⟨.breplace729_679,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_58,by decide +kernel⟩,⟨.breplace729_301,by decide +kernel⟩,⟨.btickets729_544,by decide +kernel⟩⟩,⟨⟨.breplace729_139,by decide +kernel⟩,⟨.breplace729_382,by decide +kernel⟩,⟨.breplace729_625,by decide +kernel⟩⟩,⟨⟨.breplace729_220,by decide +kernel⟩,⟨.breplace729_463,by decide +kernel⟩,⟨.breplace729_706,by decide +kernel⟩⟩⟩⟩

private theorem q5 : Good sub5 :=
  ⟨⟨⟨⟨.breplace729_5,by decide +kernel⟩,⟨.breplace729_248,by decide +kernel⟩,⟨.breplace729_491,by decide +kernel⟩⟩,⟨⟨.breplace729_86,by decide +kernel⟩,⟨.breplace729_329,by decide +kernel⟩,⟨.breplace729_572,by decide +kernel⟩⟩,⟨⟨.breplace729_167,by decide +kernel⟩,⟨.breplace729_410,by decide +kernel⟩,⟨.breplace729_653,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_32,by decide +kernel⟩,⟨⟨.breplace2187_275,by decide +kernel⟩,⟨.breplace2187_1004,by decide +kernel⟩,⟨.breplace2187_1733,by decide +kernel⟩⟩,⟨.breplace729_518,by decide +kernel⟩⟩,⟨⟨.btickets729_113,by decide +kernel⟩,⟨.breplace729_356,by decide +kernel⟩,⟨.breplace729_599,by decide +kernel⟩⟩,⟨⟨.breplace729_194,by decide +kernel⟩,⟨.btickets729_437,by decide +kernel⟩,⟨.breplace729_680,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_59,by decide +kernel⟩,⟨.breplace729_302,by decide +kernel⟩,⟨.breplace729_545,by decide +kernel⟩⟩,⟨⟨.breplace729_140,by decide +kernel⟩,⟨.breplace729_383,by decide +kernel⟩,⟨.breplace729_626,by decide +kernel⟩⟩,⟨⟨.breplace729_221,by decide +kernel⟩,⟨.breplace729_464,by decide +kernel⟩,⟨.breplace729_707,by decide +kernel⟩⟩⟩⟩

private theorem q6 : Good sub6 :=
  ⟨⟨⟨⟨.breplace729_6,by decide +kernel⟩,⟨.breplace729_249,by decide +kernel⟩,⟨.breplace729_492,by decide +kernel⟩⟩,⟨⟨.breplace729_87,by decide +kernel⟩,⟨.breplace729_330,by decide +kernel⟩,⟨⟨⟨.breplace6561_573,by decide +kernel⟩,⟨.breplace6561_2760,by decide +kernel⟩,⟨⟨.breplace19683_4947,by decide +kernel⟩,⟨.breplace19683_11508,by decide +kernel⟩,⟨.breplace19683_18069,by decide +kernel⟩⟩⟩,⟨.breplace2187_1302,by decide +kernel⟩,⟨⟨.breplace6561_2031,by decide +kernel⟩,⟨.breplace6561_4218,by decide +kernel⟩,⟨.breplace6561_6405,by decide +kernel⟩⟩⟩⟩,⟨.breplace243_168,by decide +kernel⟩⟩,⟨⟨⟨⟨.breplace2187_33,by decide +kernel⟩,⟨.breplace2187_762,by decide +kernel⟩,⟨.breplace2187_1491,by decide +kernel⟩⟩,⟨.breplace729_276,by decide +kernel⟩,⟨.breplace729_519,by decide +kernel⟩⟩,⟨.breplace243_114,by decide +kernel⟩,⟨⟨.breplace729_195,by decide +kernel⟩,⟨.breplace729_438,by decide +kernel⟩,⟨.btickets729_681,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_60,by decide +kernel⟩,⟨.breplace729_303,by decide +kernel⟩,⟨.breplace729_546,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_141,by decide +kernel⟩,⟨.breplace2187_870,by decide +kernel⟩,⟨.breplace2187_1599,by decide +kernel⟩⟩,⟨.breplace729_384,by decide +kernel⟩,⟨.breplace729_627,by decide +kernel⟩⟩,⟨⟨.breplace729_222,by decide +kernel⟩,⟨.breplace729_465,by decide +kernel⟩,⟨⟨.breplace2187_708,by decide +kernel⟩,⟨.breplace2187_1437,by decide +kernel⟩,⟨.breplace2187_2166,by decide +kernel⟩⟩⟩⟩⟩

private theorem q7 : Good sub7 :=
  ⟨⟨⟨⟨.breplace729_7,by decide +kernel⟩,⟨.btickets729_250,by decide +kernel⟩,⟨.breplace729_493,by decide +kernel⟩⟩,⟨⟨.breplace729_88,by decide +kernel⟩,⟨.breplace729_331,by decide +kernel⟩,⟨.breplace729_574,by decide +kernel⟩⟩,⟨⟨.breplace729_169,by decide +kernel⟩,⟨.breplace729_412,by decide +kernel⟩,⟨.breplace729_655,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_34,by decide +kernel⟩,⟨.breplace729_277,by decide +kernel⟩,⟨.breplace729_520,by decide +kernel⟩⟩,⟨⟨.breplace729_115,by decide +kernel⟩,⟨.breplace729_358,by decide +kernel⟩,⟨⟨.breplace2187_601,by decide +kernel⟩,⟨.breplace2187_1330,by decide +kernel⟩,⟨.breplace2187_2059,by decide +kernel⟩⟩⟩,⟨.breplace243_196,by decide +kernel⟩⟩,⟨⟨⟨.breplace729_61,by decide +kernel⟩,⟨.breplace729_304,by decide +kernel⟩,⟨.breplace729_547,by decide +kernel⟩⟩,⟨.breplace243_142,by decide +kernel⟩,⟨⟨.btickets729_223,by decide +kernel⟩,⟨.breplace729_466,by decide +kernel⟩,⟨.breplace729_709,by decide +kernel⟩⟩⟩⟩

private theorem q8 : Good sub8 :=
  ⟨⟨⟨.breplace243_8,by decide +kernel⟩,⟨⟨.breplace729_89,by decide +kernel⟩,⟨.breplace729_332,by decide +kernel⟩,⟨.btickets729_575,by decide +kernel⟩⟩,⟨.breplace243_170,by decide +kernel⟩⟩,⟨.breplace81_35,by decide +kernel⟩,⟨⟨⟨.breplace729_62,by decide +kernel⟩,⟨.breplace729_305,by decide +kernel⟩,⟨.breplace729_548,by decide +kernel⟩⟩,⟨⟨.breplace729_143,by decide +kernel⟩,⟨.breplace729_386,by decide +kernel⟩,⟨.breplace729_629,by decide +kernel⟩⟩,⟨⟨.breplace729_224,by decide +kernel⟩,⟨.breplace729_467,by decide +kernel⟩,⟨.breplace729_710,by decide +kernel⟩⟩⟩⟩

private theorem q9 : Good sub9 :=
  ⟨⟨⟨⟨.breplace729_9,by decide +kernel⟩,⟨.breplace729_252,by decide +kernel⟩,⟨.breplace729_495,by decide +kernel⟩⟩,⟨⟨.breplace729_90,by decide +kernel⟩,⟨.breplace729_333,by decide +kernel⟩,⟨.breplace729_576,by decide +kernel⟩⟩,⟨⟨.breplace729_171,by decide +kernel⟩,⟨.breplace729_414,by decide +kernel⟩,⟨.breplace729_657,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_36,by decide +kernel⟩,⟨.breplace729_279,by decide +kernel⟩,⟨.breplace729_522,by decide +kernel⟩⟩,⟨.breplace243_117,by decide +kernel⟩,⟨⟨.breplace729_198,by decide +kernel⟩,⟨.breplace729_441,by decide +kernel⟩,⟨.breplace729_684,by decide +kernel⟩⟩⟩,⟨⟨⟨.btickets729_63,by decide +kernel⟩,⟨.breplace729_306,by decide +kernel⟩,⟨.breplace729_549,by decide +kernel⟩⟩,⟨⟨.breplace729_144,by decide +kernel⟩,⟨.breplace729_387,by decide +kernel⟩,⟨.breplace729_630,by decide +kernel⟩⟩,⟨⟨.breplace729_225,by decide +kernel⟩,⟨.breplace729_468,by decide +kernel⟩,⟨.breplace729_711,by decide +kernel⟩⟩⟩⟩

private theorem q10 : Good sub10 :=
  ⟨⟨⟨⟨.breplace729_10,by decide +kernel⟩,⟨.breplace729_253,by decide +kernel⟩,⟨.btickets729_496,by decide +kernel⟩⟩,⟨⟨.breplace729_91,by decide +kernel⟩,⟨.breplace729_334,by decide +kernel⟩,⟨.breplace729_577,by decide +kernel⟩⟩,⟨⟨.breplace729_172,by decide +kernel⟩,⟨.breplace729_415,by decide +kernel⟩,⟨.breplace729_658,by decide +kernel⟩⟩⟩,⟨.btickets81_37,by decide +kernel⟩,⟨⟨⟨.breplace729_64,by decide +kernel⟩,⟨.breplace729_307,by decide +kernel⟩,⟨.breplace729_550,by decide +kernel⟩⟩,⟨.breplace243_145,by decide +kernel⟩,⟨⟨.breplace729_226,by decide +kernel⟩,⟨⟨.breplace2187_469,by decide +kernel⟩,⟨.breplace2187_1198,by decide +kernel⟩,⟨.breplace2187_1927,by decide +kernel⟩⟩,⟨.breplace729_712,by decide +kernel⟩⟩⟩⟩

private theorem q11 : Good sub11 :=
  ⟨⟨⟨⟨.breplace729_11,by decide +kernel⟩,⟨.breplace729_254,by decide +kernel⟩,⟨.breplace729_497,by decide +kernel⟩⟩,⟨⟨.breplace729_92,by decide +kernel⟩,⟨.breplace729_335,by decide +kernel⟩,⟨.breplace729_578,by decide +kernel⟩⟩,⟨⟨.breplace729_173,by decide +kernel⟩,⟨.breplace729_416,by decide +kernel⟩,⟨.breplace729_659,by decide +kernel⟩⟩⟩,⟨⟨⟨.btickets729_38,by decide +kernel⟩,⟨.breplace729_281,by decide +kernel⟩,⟨.btickets729_524,by decide +kernel⟩⟩,⟨.breplace243_119,by decide +kernel⟩,⟨⟨.breplace729_200,by decide +kernel⟩,⟨.breplace729_443,by decide +kernel⟩,⟨.breplace729_686,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_65,by decide +kernel⟩,⟨.breplace729_308,by decide +kernel⟩,⟨⟨.breplace2187_551,by decide +kernel⟩,⟨.breplace2187_1280,by decide +kernel⟩,⟨.breplace2187_2009,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_146,by decide +kernel⟩,⟨.breplace729_389,by decide +kernel⟩,⟨.breplace729_632,by decide +kernel⟩⟩,⟨⟨.breplace729_227,by decide +kernel⟩,⟨.btickets729_470,by decide +kernel⟩,⟨.breplace729_713,by decide +kernel⟩⟩⟩⟩

private theorem q12 : Good sub12 :=
  ⟨⟨⟨⟨.btickets729_12,by decide +kernel⟩,⟨.breplace729_255,by decide +kernel⟩,⟨.breplace729_498,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_93,by decide +kernel⟩,⟨.breplace2187_822,by decide +kernel⟩,⟨.breplace2187_1551,by decide +kernel⟩⟩,⟨.breplace729_336,by decide +kernel⟩,⟨⟨.breplace2187_579,by decide +kernel⟩,⟨.breplace2187_1308,by decide +kernel⟩,⟨.breplace2187_2037,by decide +kernel⟩⟩⟩,⟨⟨.btickets729_174,by decide +kernel⟩,⟨.breplace729_417,by decide +kernel⟩,⟨.breplace729_660,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_39,by decide +kernel⟩,⟨.breplace243_120,by decide +kernel⟩,⟨.breplace243_201,by decide +kernel⟩⟩,⟨⟨⟨.breplace729_66,by decide +kernel⟩,⟨.breplace729_309,by decide +kernel⟩,⟨.breplace729_552,by decide +kernel⟩⟩,⟨.breplace243_147,by decide +kernel⟩,⟨⟨.breplace729_228,by decide +kernel⟩,⟨.breplace729_471,by decide +kernel⟩,⟨.breplace729_714,by decide +kernel⟩⟩⟩⟩

private theorem q13 : Good sub13 :=
  ⟨⟨⟨⟨⟨.breplace2187_13,by decide +kernel⟩,⟨.breplace2187_742,by decide +kernel⟩,⟨.breplace2187_1471,by decide +kernel⟩⟩,⟨.breplace729_256,by decide +kernel⟩,⟨.btickets729_499,by decide +kernel⟩⟩,⟨⟨.breplace729_94,by decide +kernel⟩,⟨.breplace729_337,by decide +kernel⟩,⟨.breplace729_580,by decide +kernel⟩⟩,⟨⟨.breplace729_175,by decide +kernel⟩,⟨⟨.breplace2187_418,by decide +kernel⟩,⟨.breplace2187_1147,by decide +kernel⟩,⟨.breplace2187_1876,by decide +kernel⟩⟩,⟨.breplace729_661,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_40,by decide +kernel⟩,⟨⟨.breplace2187_283,by decide +kernel⟩,⟨.breplace2187_1012,by decide +kernel⟩,⟨.breplace2187_1741,by decide +kernel⟩⟩,⟨.breplace729_526,by decide +kernel⟩⟩,⟨⟨.breplace729_121,by decide +kernel⟩,⟨.breplace729_364,by decide +kernel⟩,⟨⟨.breplace2187_607,by decide +kernel⟩,⟨.breplace2187_1336,by decide +kernel⟩,⟨.breplace2187_2065,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_202,by decide +kernel⟩,⟨.breplace729_445,by decide +kernel⟩,⟨.breplace729_688,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_67,by decide +kernel⟩,⟨.breplace243_148,by decide +kernel⟩,⟨.btickets243_229,by decide +kernel⟩⟩⟩

private theorem q14 : Good sub14 :=
  ⟨⟨⟨⟨.btickets729_14,by decide +kernel⟩,⟨.breplace729_257,by decide +kernel⟩,⟨.breplace729_500,by decide +kernel⟩⟩,⟨⟨.breplace729_95,by decide +kernel⟩,⟨.breplace729_338,by decide +kernel⟩,⟨⟨.breplace2187_581,by decide +kernel⟩,⟨.breplace2187_1310,by decide +kernel⟩,⟨.breplace2187_2039,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_176,by decide +kernel⟩,⟨.breplace729_419,by decide +kernel⟩,⟨.breplace729_662,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_41,by decide +kernel⟩,⟨.breplace243_122,by decide +kernel⟩,⟨⟨.breplace729_203,by decide +kernel⟩,⟨.breplace729_446,by decide +kernel⟩,⟨⟨.breplace2187_689,by decide +kernel⟩,⟨.breplace2187_1418,by decide +kernel⟩,⟨.breplace2187_2147,by decide +kernel⟩⟩⟩⟩,⟨⟨.btickets243_68,by decide +kernel⟩,⟨⟨.breplace729_149,by decide +kernel⟩,⟨.btickets729_392,by decide +kernel⟩,⟨.btickets729_635,by decide +kernel⟩⟩,⟨⟨.breplace729_230,by decide +kernel⟩,⟨.breplace729_473,by decide +kernel⟩,⟨.breplace729_716,by decide +kernel⟩⟩⟩⟩

private theorem q15 : Good sub15 :=
  ⟨⟨⟨.breplace243_15,by decide +kernel⟩,⟨⟨.breplace729_96,by decide +kernel⟩,⟨⟨.breplace2187_339,by decide +kernel⟩,⟨.breplace2187_1068,by decide +kernel⟩,⟨.breplace2187_1797,by decide +kernel⟩⟩,⟨.breplace729_582,by decide +kernel⟩⟩,⟨⟨.btickets729_177,by decide +kernel⟩,⟨.breplace729_420,by decide +kernel⟩,⟨⟨.breplace2187_663,by decide +kernel⟩,⟨.breplace2187_1392,by decide +kernel⟩,⟨.breplace2187_2121,by decide +kernel⟩⟩⟩⟩,⟨⟨⟨.breplace729_42,by decide +kernel⟩,⟨.breplace729_285,by decide +kernel⟩,⟨.breplace729_528,by decide +kernel⟩⟩,⟨⟨.btickets729_123,by decide +kernel⟩,⟨.breplace729_366,by decide +kernel⟩,⟨.breplace729_609,by decide +kernel⟩⟩,⟨.breplace243_204,by decide +kernel⟩⟩,⟨⟨⟨.breplace729_69,by decide +kernel⟩,⟨.breplace729_312,by decide +kernel⟩,⟨.breplace729_555,by decide +kernel⟩⟩,⟨⟨.breplace729_150,by decide +kernel⟩,⟨⟨.breplace2187_393,by decide +kernel⟩,⟨.breplace2187_1122,by decide +kernel⟩,⟨.breplace2187_1851,by decide +kernel⟩⟩,⟨.btickets729_636,by decide +kernel⟩⟩,⟨⟨.breplace729_231,by decide +kernel⟩,⟨.breplace729_474,by decide +kernel⟩,⟨⟨.breplace2187_717,by decide +kernel⟩,⟨.breplace2187_1446,by decide +kernel⟩,⟨.breplace2187_2175,by decide +kernel⟩⟩⟩⟩⟩

private theorem q16 : Good sub16 :=
  ⟨⟨⟨⟨.breplace729_16,by decide +kernel⟩,⟨.breplace729_259,by decide +kernel⟩,⟨.btickets729_502,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_97,by decide +kernel⟩,⟨.breplace2187_826,by decide +kernel⟩,⟨.breplace2187_1555,by decide +kernel⟩⟩,⟨.breplace729_340,by decide +kernel⟩,⟨⟨.breplace2187_583,by decide +kernel⟩,⟨.breplace2187_1312,by decide +kernel⟩,⟨.breplace2187_2041,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_178,by decide +kernel⟩,⟨.breplace729_421,by decide +kernel⟩,⟨⟨.breplace2187_664,by decide +kernel⟩,⟨.breplace2187_1393,by decide +kernel⟩,⟨.breplace2187_2122,by decide +kernel⟩⟩⟩⟩,⟨⟨⟨.breplace729_43,by decide +kernel⟩,⟨.breplace729_286,by decide +kernel⟩,⟨.breplace729_529,by decide +kernel⟩⟩,⟨.breplace243_124,by decide +kernel⟩,⟨⟨.breplace729_205,by decide +kernel⟩,⟨.breplace729_448,by decide +kernel⟩,⟨⟨.breplace2187_691,by decide +kernel⟩,⟨.breplace2187_1420,by decide +kernel⟩,⟨.breplace2187_2149,by decide +kernel⟩⟩⟩⟩,⟨⟨⟨.breplace729_70,by decide +kernel⟩,⟨.breplace729_313,by decide +kernel⟩,⟨.breplace729_556,by decide +kernel⟩⟩,⟨.breplace243_151,by decide +kernel⟩,⟨⟨.breplace729_232,by decide +kernel⟩,⟨.breplace729_475,by decide +kernel⟩,⟨.breplace729_718,by decide +kernel⟩⟩⟩⟩

private theorem q17 : Good sub17 :=
  ⟨⟨⟨⟨.breplace729_17,by decide +kernel⟩,⟨.breplace729_260,by decide +kernel⟩,⟨.breplace729_503,by decide +kernel⟩⟩,⟨⟨.breplace729_98,by decide +kernel⟩,⟨.breplace729_341,by decide +kernel⟩,⟨.breplace729_584,by decide +kernel⟩⟩,⟨⟨.breplace729_179,by decide +kernel⟩,⟨⟨.breplace2187_422,by decide +kernel⟩,⟨.breplace2187_1151,by decide +kernel⟩,⟨.breplace2187_1880,by decide +kernel⟩⟩,⟨.breplace729_665,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_44,by decide +kernel⟩,⟨.breplace729_287,by decide +kernel⟩,⟨.breplace729_530,by decide +kernel⟩⟩,⟨.breplace243_125,by decide +kernel⟩,⟨⟨⟨.breplace2187_206,by decide +kernel⟩,⟨.breplace2187_935,by decide +kernel⟩,⟨.breplace2187_1664,by decide +kernel⟩⟩,⟨.btickets729_449,by decide +kernel⟩,⟨.breplace729_692,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_71,by decide +kernel⟩,⟨.breplace243_152,by decide +kernel⟩,⟨⟨.breplace729_233,by decide +kernel⟩,⟨.breplace729_476,by decide +kernel⟩,⟨.breplace729_719,by decide +kernel⟩⟩⟩⟩

private theorem q18 : Good sub18 :=
  ⟨⟨⟨.breplace243_18,by decide +kernel⟩,⟨.breplace243_99,by decide +kernel⟩,⟨⟨.breplace729_180,by decide +kernel⟩,⟨⟨.breplace2187_423,by decide +kernel⟩,⟨.breplace2187_1152,by decide +kernel⟩,⟨.breplace2187_1881,by decide +kernel⟩⟩,⟨.breplace729_666,by decide +kernel⟩⟩⟩,⟨⟨⟨.btickets729_45,by decide +kernel⟩,⟨.breplace729_288,by decide +kernel⟩,⟨⟨.breplace2187_531,by decide +kernel⟩,⟨.breplace2187_1260,by decide +kernel⟩,⟨.breplace2187_1989,by decide +kernel⟩⟩⟩,⟨.breplace243_126,by decide +kernel⟩,⟨⟨.breplace729_207,by decide +kernel⟩,⟨.btickets729_450,by decide +kernel⟩,⟨.breplace729_693,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_72,by decide +kernel⟩,⟨.breplace729_315,by decide +kernel⟩,⟨.breplace729_558,by decide +kernel⟩⟩,⟨⟨.breplace729_153,by decide +kernel⟩,⟨.breplace729_396,by decide +kernel⟩,⟨.breplace729_639,by decide +kernel⟩⟩,⟨.breplace243_234,by decide +kernel⟩⟩⟩

private theorem q19 : Good sub19 :=
  ⟨⟨⟨⟨⟨.breplace2187_19,by decide +kernel⟩,⟨.breplace2187_748,by decide +kernel⟩,⟨.breplace2187_1477,by decide +kernel⟩⟩,⟨.breplace729_262,by decide +kernel⟩,⟨.breplace729_505,by decide +kernel⟩⟩,⟨.breplace243_100,by decide +kernel⟩,⟨⟨.breplace729_181,by decide +kernel⟩,⟨.breplace729_424,by decide +kernel⟩,⟨.breplace729_667,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_46,by decide +kernel⟩,⟨.breplace729_289,by decide +kernel⟩,⟨.btickets729_532,by decide +kernel⟩⟩,⟨.breplace243_127,by decide +kernel⟩,⟨⟨.breplace729_208,by decide +kernel⟩,⟨.breplace729_451,by decide +kernel⟩,⟨.breplace729_694,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_73,by decide +kernel⟩,⟨⟨.breplace729_154,by decide +kernel⟩,⟨⟨.breplace2187_397,by decide +kernel⟩,⟨.breplace2187_1126,by decide +kernel⟩,⟨.breplace2187_1855,by decide +kernel⟩⟩,⟨⟨.breplace2187_640,by decide +kernel⟩,⟨.breplace2187_1369,by decide +kernel⟩,⟨.breplace2187_2098,by decide +kernel⟩⟩⟩,⟨⟨.breplace729_235,by decide +kernel⟩,⟨.breplace729_478,by decide +kernel⟩,⟨.breplace729_721,by decide +kernel⟩⟩⟩⟩

private theorem q20 : Good sub20 :=
  ⟨⟨.breplace81_20,by decide +kernel⟩,⟨⟨.breplace243_47,by decide +kernel⟩,⟨⟨.breplace729_128,by decide +kernel⟩,⟨.breplace729_371,by decide +kernel⟩,⟨.breplace729_614,by decide +kernel⟩⟩,⟨⟨.breplace729_209,by decide +kernel⟩,⟨.breplace729_452,by decide +kernel⟩,⟨.breplace729_695,by decide +kernel⟩⟩⟩,⟨⟨⟨⟨.breplace2187_74,by decide +kernel⟩,⟨.breplace2187_803,by decide +kernel⟩,⟨.breplace2187_1532,by decide +kernel⟩⟩,⟨.breplace729_317,by decide +kernel⟩,⟨⟨.breplace2187_560,by decide +kernel⟩,⟨.breplace2187_1289,by decide +kernel⟩,⟨.breplace2187_2018,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace2187_155,by decide +kernel⟩,⟨.breplace2187_884,by decide +kernel⟩,⟨.breplace2187_1613,by decide +kernel⟩⟩,⟨.breplace729_398,by decide +kernel⟩,⟨⟨.breplace2187_641,by decide +kernel⟩,⟨.breplace2187_1370,by decide +kernel⟩,⟨.breplace2187_2099,by decide +kernel⟩⟩⟩,⟨.breplace243_236,by decide +kernel⟩⟩⟩

private theorem q21 : Good sub21 :=
  ⟨⟨⟨⟨.breplace729_21,by decide +kernel⟩,⟨.breplace729_264,by decide +kernel⟩,⟨.breplace729_507,by decide +kernel⟩⟩,⟨⟨.breplace729_102,by decide +kernel⟩,⟨.breplace729_345,by decide +kernel⟩,⟨.breplace729_588,by decide +kernel⟩⟩,⟨⟨.breplace729_183,by decide +kernel⟩,⟨.breplace729_426,by decide +kernel⟩,⟨.breplace729_669,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_48,by decide +kernel⟩,⟨.breplace729_291,by decide +kernel⟩,⟨.breplace729_534,by decide +kernel⟩⟩,⟨.breplace243_129,by decide +kernel⟩,⟨.breplace243_210,by decide +kernel⟩⟩,⟨⟨⟨.breplace729_75,by decide +kernel⟩,⟨.breplace729_318,by decide +kernel⟩,⟨.breplace729_561,by decide +kernel⟩⟩,⟨⟨.breplace729_156,by decide +kernel⟩,⟨.breplace729_399,by decide +kernel⟩,⟨.breplace729_642,by decide +kernel⟩⟩,⟨⟨.breplace729_237,by decide +kernel⟩,⟨⟨.breplace2187_480,by decide +kernel⟩,⟨.breplace2187_1209,by decide +kernel⟩,⟨.breplace2187_1938,by decide +kernel⟩⟩,⟨⟨.breplace2187_723,by decide +kernel⟩,⟨.breplace2187_1452,by decide +kernel⟩,⟨.breplace2187_2181,by decide +kernel⟩⟩⟩⟩⟩

private theorem q22 : Good sub22 :=
  ⟨⟨⟨⟨.breplace729_22,by decide +kernel⟩,⟨.breplace729_265,by decide +kernel⟩,⟨.breplace729_508,by decide +kernel⟩⟩,⟨.breplace243_103,by decide +kernel⟩,⟨⟨⟨.breplace2187_184,by decide +kernel⟩,⟨.breplace2187_913,by decide +kernel⟩,⟨.breplace2187_1642,by decide +kernel⟩⟩,⟨.breplace729_427,by decide +kernel⟩,⟨.breplace729_670,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_49,by decide +kernel⟩,⟨.breplace729_292,by decide +kernel⟩,⟨.breplace729_535,by decide +kernel⟩⟩,⟨.breplace243_130,by decide +kernel⟩,⟨.breplace243_211,by decide +kernel⟩⟩,⟨⟨⟨⟨.breplace2187_76,by decide +kernel⟩,⟨.breplace2187_805,by decide +kernel⟩,⟨.breplace2187_1534,by decide +kernel⟩⟩,⟨.breplace729_319,by decide +kernel⟩,⟨.breplace729_562,by decide +kernel⟩⟩,⟨.breplace243_157,by decide +kernel⟩,⟨.breplace243_238,by decide +kernel⟩⟩⟩

private theorem q23 : Good sub23 :=
  ⟨⟨⟨⟨.breplace729_23,by decide +kernel⟩,⟨.breplace729_266,by decide +kernel⟩,⟨.breplace729_509,by decide +kernel⟩⟩,⟨⟨.breplace729_104,by decide +kernel⟩,⟨.breplace729_347,by decide +kernel⟩,⟨.breplace729_590,by decide +kernel⟩⟩,⟨⟨.breplace729_185,by decide +kernel⟩,⟨.breplace729_428,by decide +kernel⟩,⟨.breplace729_671,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_50,by decide +kernel⟩,⟨.breplace729_293,by decide +kernel⟩,⟨.breplace729_536,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_131,by decide +kernel⟩,⟨.breplace2187_860,by decide +kernel⟩,⟨.breplace2187_1589,by decide +kernel⟩⟩,⟨.btickets729_374,by decide +kernel⟩,⟨.breplace729_617,by decide +kernel⟩⟩,⟨⟨.breplace729_212,by decide +kernel⟩,⟨.breplace729_455,by decide +kernel⟩,⟨.breplace729_698,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_77,by decide +kernel⟩,⟨.breplace729_320,by decide +kernel⟩,⟨.breplace729_563,by decide +kernel⟩⟩,⟨.breplace243_158,by decide +kernel⟩,⟨⟨.breplace729_239,by decide +kernel⟩,⟨.btickets729_482,by decide +kernel⟩,⟨.breplace729_725,by decide +kernel⟩⟩⟩⟩

private theorem q24 : Good sub24 :=
  ⟨⟨.btickets81_24,by decide +kernel⟩,⟨⟨⟨.breplace729_51,by decide +kernel⟩,⟨.breplace729_294,by decide +kernel⟩,⟨.breplace729_537,by decide +kernel⟩⟩,⟨⟨.breplace729_132,by decide +kernel⟩,⟨.breplace729_375,by decide +kernel⟩,⟨.btickets729_618,by decide +kernel⟩⟩,⟨⟨.breplace729_213,by decide +kernel⟩,⟨⟨.breplace2187_456,by decide +kernel⟩,⟨.breplace2187_1185,by decide +kernel⟩,⟨.breplace2187_1914,by decide +kernel⟩⟩,⟨.breplace729_699,by decide +kernel⟩⟩⟩,⟨⟨.breplace243_78,by decide +kernel⟩,⟨⟨.breplace729_159,by decide +kernel⟩,⟨.breplace729_402,by decide +kernel⟩,⟨.breplace729_645,by decide +kernel⟩⟩,⟨⟨.breplace729_240,by decide +kernel⟩,⟨.breplace729_483,by decide +kernel⟩,⟨.breplace729_726,by decide +kernel⟩⟩⟩⟩

private theorem q25 : Good sub25 :=
  ⟨⟨⟨.breplace243_25,by decide +kernel⟩,⟨⟨⟨.breplace2187_106,by decide +kernel⟩,⟨.breplace2187_835,by decide +kernel⟩,⟨.breplace2187_1564,by decide +kernel⟩⟩,⟨⟨.breplace2187_349,by decide +kernel⟩,⟨.breplace2187_1078,by decide +kernel⟩,⟨.breplace2187_1807,by decide +kernel⟩⟩,⟨.breplace729_592,by decide +kernel⟩⟩,⟨⟨.breplace729_187,by decide +kernel⟩,⟨.breplace729_430,by decide +kernel⟩,⟨.breplace729_673,by decide +kernel⟩⟩⟩,⟨⟨⟨.breplace729_52,by decide +kernel⟩,⟨.btickets729_295,by decide +kernel⟩,⟨.breplace729_538,by decide +kernel⟩⟩,⟨⟨.breplace729_133,by decide +kernel⟩,⟨⟨.breplace2187_376,by decide +kernel⟩,⟨.breplace2187_1105,by decide +kernel⟩,⟨.breplace2187_1834,by decide +kernel⟩⟩,⟨.breplace729_619,by decide +kernel⟩⟩,⟨⟨⟨.breplace2187_214,by decide +kernel⟩,⟨.breplace2187_943,by decide +kernel⟩,⟨.breplace2187_1672,by decide +kernel⟩⟩,⟨.breplace729_457,by decide +kernel⟩,⟨⟨.breplace2187_700,by decide +kernel⟩,⟨.breplace2187_1429,by decide +kernel⟩,⟨.breplace2187_2158,by decide +kernel⟩⟩⟩⟩,⟨⟨⟨.breplace729_79,by decide +kernel⟩,⟨.breplace729_322,by decide +kernel⟩,⟨.breplace729_565,by decide +kernel⟩⟩,⟨.breplace243_160,by decide +kernel⟩,⟨⟨.breplace729_241,by decide +kernel⟩,⟨.breplace729_484,by decide +kernel⟩,⟨.breplace729_727,by decide +kernel⟩⟩⟩⟩

private theorem q26 : Good sub26 :=
  ⟨⟨⟨⟨.breplace729_26,by decide +kernel⟩,⟨.breplace729_269,by decide +kernel⟩,⟨.breplace729_512,by decide +kernel⟩⟩,⟨⟨.breplace729_107,by decide +kernel⟩,⟨.breplace729_350,by decide +kernel⟩,⟨.breplace729_593,by decide +kernel⟩⟩,⟨⟨.breplace729_188,by decide +kernel⟩,⟨.breplace729_431,by decide +kernel⟩,⟨.breplace729_674,by decide +kernel⟩⟩⟩,⟨⟨⟨⟨⟨.breplace6561_53,by decide +kernel⟩,⟨.breplace6561_2240,by decide +kernel⟩,⟨.breplace6561_4427,by decide +kernel⟩⟩,⟨.breplace2187_782,by decide +kernel⟩,⟨.breplace2187_1511,by decide +kernel⟩⟩,⟨.breplace729_296,by decide +kernel⟩,⟨.breplace729_539,by decide +kernel⟩⟩,⟨.breplace243_134,by decide +kernel⟩,⟨⟨.breplace729_215,by decide +kernel⟩,⟨.breplace729_458,by decide +kernel⟩,⟨⟨.breplace2187_701,by decide +kernel⟩,⟨.breplace2187_1430,by decide +kernel⟩,⟨.breplace2187_2159,by decide +kernel⟩⟩⟩⟩,⟨⟨⟨.breplace729_80,by decide +kernel⟩,⟨⟨.breplace2187_323,by decide +kernel⟩,⟨.breplace2187_1052,by decide +kernel⟩,⟨.breplace2187_1781,by decide +kernel⟩⟩,⟨.breplace729_566,by decide +kernel⟩⟩,⟨.btickets243_161,by decide +kernel⟩,⟨⟨.breplace729_242,by decide +kernel⟩,⟨.breplace729_485,by decide +kernel⟩,⟨.breplace729_728,by decide +kernel⟩⟩⟩⟩

private theorem all_good : Good catalogue :=
  ⟨⟨⟨q0,q9,q18⟩,⟨q3,q12,q21⟩,⟨q6,q15,q24⟩⟩,⟨⟨q1,q10,q19⟩,⟨q4,q13,q22⟩,⟨q7,q16,q25⟩⟩,⟨⟨q2,q11,q20⟩,⟨q5,q14,q23⟩,⟨q8,q17,q26⟩⟩⟩

private theorem request_facts {b g : ℕ} (one : b%576=82) (hit : g ∈ requests b) : GateFacts b g := by
  have same : 82+576*(b/576)=b := by omega
  have checked := all_facts catalogue all_good (b/576) g hit
  simpa only [same] using checked

private def ExitFacts (b g : ℕ) : Prop :=
  (g%2304=2098 ∧ g≤cap true (grade (idx b))*b) ∨
  (g%4608=946 ∧ g≤cap false (grade (idx b))*b ∧ SixDonor g)

private theorem exit_facts {b g : ℕ} (one : b%576=82) (hit : Boundary b g) : ExitFacts b g := by
  revert one
  induction hit with
  | direct edge outside =>
    intro one
    rcases request_facts one edge with own|five|six
    · exact (outside own.1).elim
    · exact Or.inl five
    · exact Or.inr six
  | viaOwn edge next _ ih =>
    intro one
    rcases request_facts one edge with own|five|six
    · rcases ih next with out|out
      · exact Or.inl ⟨out.1,out.2.trans own.2.1⟩
      · exact Or.inr ⟨out.1,out.2.1.trans own.2.2,out.2.2⟩
    · obtain ⟨row,_⟩ := five
      omega
    · obtain ⟨row,_,_⟩ := six
      omega

theorem boundary_six {b g : ℕ} (one : b%576=82) (hit : Boundary b g) (six : g%4608=946) :
    Row314TwoFamilyIndependentFootprints.CheapSix g := by
  rcases exit_facts one hit with f|s
  · obtain ⟨row,_⟩ := f
    omega
  · exact Or.inl s.2.2

theorem boundary_spec {b g : ℕ} (one : b%576=82) (hit : Boundary b g) :
    (g%2304=2098 ∧ g<2^147*b) ∨ (g%4608=946 ∧ g<2^157*b) := by
  have pos : 0<b := by omega
  rcases exit_facts one hit with f|s
  · exact Or.inl ⟨f.1,lt_of_le_of_lt f.2 (Nat.mul_lt_mul_of_pos_right (five_limit _) pos)⟩
  · exact Or.inr ⟨s.1,lt_of_le_of_lt s.2.1 (Nat.mul_lt_mul_of_pos_right (six_limit _) pos)⟩

#print axioms boundary_six
#print axioms boundary_spec

end CollatzConjecture.Row314OwnGradeBoundaryFacts
