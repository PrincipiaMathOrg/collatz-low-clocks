import Collatz.Community.Ledger.ForwardSourceReduction

/-! A finite certificate of an ordinary orbit meeting between an affine
    physical arm and a smaller affine representative, at every cofactor. -/

namespace CollatzConjecture.MixedAffineSourceRule

open Function TriplingOneFamilySparseRequests

structure Arm where
  forward : ℕ
  backward : ℕ
  base : ℕ
  stride : ℕ

structure Entry where
  request : RequestRay
  lower : Arm
  upper : Arm

def armOK (r : RequestRay) (a b : ℕ) (w : Arm) : Bool :=
  decide (0 < w.base ∧ w.base < r.sourceBase ∧ w.stride ≤ r.sourceStride ∧
    2^w.forward ∣ b ∧ 2^w.backward ∣ w.stride ∧
    shortcutStep^[w.forward] a = shortcutStep^[w.backward] w.base ∧
    shortcutSlope w.forward a*(b/2^w.forward) =
      shortcutSlope w.backward w.base*(w.stride/2^w.backward))

def valid (e : Entry) : Bool :=
  decide (0 < e.request.parentBase) &&
    armOK e.request e.request.parentBase e.request.parentStride e.lower &&
    armOK e.request (9*e.request.parentBase-1) (9*e.request.parentStride) e.upper

theorem arm_sound {r : RequestRay} {a b : ℕ} {w : Arm} (check : armOK r a b w = true) (t : ℕ) :
    ∃ x, 0 < x ∧ x < source r t ∧ OneFamilyComponentMinimum.Joined (a+b*t) x := by
  have facts : 0 < w.base ∧ w.base < r.sourceBase ∧ w.stride ≤ r.sourceStride ∧
      2^w.forward ∣ b ∧ 2^w.backward ∣ w.stride ∧
      shortcutStep^[w.forward] a = shortcutStep^[w.backward] w.base ∧
      shortcutSlope w.forward a*(b/2^w.forward) =
        shortcutSlope w.backward w.base*(w.stride/2^w.backward) := of_decide_eq_true check
  obtain ⟨pos, base, stride, left, right, eqBase, eqStride⟩ := facts
  refine ⟨w.base+w.stride*t, pos.trans_le (Nat.le_add_right ..),
    Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t stride), w.forward, w.backward, ?_⟩
  rw [ForwardSourceReduction.iterate_on_ray left, ForwardSourceReduction.iterate_on_ray right,
    eqBase, eqStride]

theorem represented {e : Entry} (check : valid e = true) :
    SourcePriceReduction.RepresentedBelow e.request := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨⟨pos, lower⟩, upper⟩ := check
  intro t
  obtain ⟨x, px, sx, jx⟩ := arm_sound lower t
  obtain ⟨y, py, sy, jy⟩ := arm_sound upper t
  have physical : 9*parent e.request t-1 =
      9*e.request.parentBase-1+(9*e.request.parentStride)*t := by
    unfold parent
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  exact ⟨x, y, px, sx, py, sy, jx, by rwa [physical]⟩

def covered (entries : List Entry) (r : RequestRay) : Bool :=
  entries.any (fun e => decide (e.request = r))

theorem covered_sound {entries : List Entry} {r : RequestRay}
    (checked : entries.all valid = true) (yes : covered entries r = true) :
    SourcePriceReduction.RepresentedBelow r := by
  obtain ⟨e, mem, same⟩ := List.any_eq_true.mp yes
  exact of_decide_eq_true same ▸ represented ((List.all_eq_true.mp checked) e mem)

theorem filtered_source_rule (entries : List Entry) (checked : entries.all valid = true)
    {rays : List RequestRay} (raw : SourceRule rays) :
    SourceRule (rays.filter (fun r => !(covered entries r))) := by
  apply SourcePriceReduction.sourceRule_filter raw
  intro r _ dropped
  apply covered_sound checked
  cases test : covered entries r with
  | true => rfl
  | false => simp [test] at dropped

def catalog : List Entry :=
  [
    ⟨⟨910491, 497664, 34531210, 18874368⟩, ⟨8, 1, 809325, 442368⟩, ⟨19, 1, 864255, 472392⟩⟩,
    ⟨⟨555099, 497664, 252632170, 226492416⟩, ⟨13, 0, 277550, 248832⟩, ⟨21, 1, 526911, 472392⟩⟩,
    ⟨⟨720987, 497664, 328129642, 226492416⟩, ⟨13, 0, 360494, 248832⟩, ⟨21, 1, 684375, 472392⟩⟩,
    ⟨⟨803931, 497664, 365878378, 226492416⟩, ⟨13, 0, 401966, 248832⟩, ⟨21, 1, 763107, 472392⟩⟩,
    ⟨⟨969819, 497664, 441375850, 226492416⟩, ⟨13, 0, 484910, 248832⟩, ⟨21, 1, 920571, 472392⟩⟩,
    ⟨⟨534363, 497664, 243194986, 226492416⟩, ⟨13, 0, 267182, 248832⟩, ⟨23, 1, 380421, 354294⟩⟩,
    ⟨⟨700251, 497664, 318692458, 226492416⟩, ⟨13, 0, 350126, 248832⟩, ⟨23, 1, 498519, 354294⟩⟩,
    ⟨⟨866139, 497664, 394189930, 226492416⟩, ⟨13, 0, 433070, 248832⟩, ⟨23, 1, 616617, 354294⟩⟩,
    ⟨⟨724123, 497664, 109852138, 75497472⟩, ⟨17, 0, 610979, 419904⟩, ⟨23, 1, 515513, 354294⟩⟩,
    ⟨⟨578203, 497664, 43857802, 37748736⟩, ⟨10, 0, 385469, 331776⟩, ⟨22, 1, 411631, 354294⟩⟩,
    ⟨⟨644127, 497664, 429418, 331776⟩, ⟨0, 0, 429418, 331776⟩, ⟨12, 1, 458563, 354294⟩⟩,
    ⟨⟨810015, 497664, 540010, 331776⟩, ⟨0, 0, 540010, 331776⟩, ⟨12, 1, 576661, 354294⟩⟩,
    ⟨⟨975903, 497664, 650602, 331776⟩, ⟨0, 0, 650602, 331776⟩, ⟨12, 1, 694759, 354294⟩⟩,
    ⟨⟨574143, 497664, 261298954, 226492416⟩, ⟨22, 2, 544987, 472392⟩, ⟨18, 1, 484433, 419904⟩⟩,
    ⟨⟨740031, 497664, 336796426, 226492416⟩, ⟨22, 2, 702451, 472392⟩, ⟨18, 1, 624401, 419904⟩⟩,
    ⟨⟨905919, 497664, 412293898, 226492416⟩, ⟨22, 2, 859915, 472392⟩, ⟨18, 1, 764369, 419904⟩⟩,
    ⟨⟨657087, 497664, 299047690, 226492416⟩, ⟨22, 2, 623719, 472392⟩, ⟨18, 1, 554417, 419904⟩⟩,
    ⟨⟨822975, 497664, 374545162, 226492416⟩, ⟨22, 2, 781183, 472392⟩, ⟨18, 1, 694385, 419904⟩⟩,
    ⟨⟨988863, 497664, 450042634, 226492416⟩, ⟨22, 2, 938647, 472392⟩, ⟨18, 1, 834353, 419904⟩⟩,
    ⟨⟨815743, 497664, 123751306, 75497472⟩, ⟨10, 1, 725105, 442368⟩, ⟨23, 1, 580739, 354294⟩⟩,
    ⟨⟨617455, 497664, 93670282, 75497472⟩, ⟨10, 1, 548849, 442368⟩, ⟨23, 1, 439575, 354294⟩⟩,
    ⟨⟨783343, 497664, 89127082, 56623104⟩, ⟨8, 1, 696305, 442368⟩, ⟨21, 1, 557673, 354294⟩⟩,
    ⟨⟨949231, 497664, 108001450, 56623104⟩, ⟨8, 1, 843761, 442368⟩, ⟨21, 1, 675771, 354294⟩⟩,
    ⟨⟨577627, 497664, 342298, 294912⟩, ⟨0, 0, 342298, 294912⟩, ⟨13, 1, 548295, 472392⟩⟩,
    ⟨⟨826459, 497664, 489754, 294912⟩, ⟨0, 0, 489754, 294912⟩, ⟨13, 1, 784491, 472392⟩⟩,
    ⟨⟨788551, 497664, 467290, 294912⟩, ⟨0, 0, 467290, 294912⟩, ⟨15, 1, 561381, 354294⟩⟩,
    ⟨⟨726343, 497664, 430426, 294912⟩, ⟨0, 0, 430426, 294912⟩, ⟨13, 1, 689459, 472392⟩⟩,
    ⟨⟨975175, 497664, 577882, 294912⟩, ⟨0, 0, 577882, 294912⟩, ⟨13, 1, 925655, 472392⟩⟩,
    ⟨⟨763071, 497664, 926086042, 603979776⟩, ⟨19, 2, 572303, 373248⟩, ⟨26, 1, 543241, 354294⟩⟩,
    ⟨⟨788223, 497664, 807140746, 509607936⟩, ⟨14, 2, 591167, 373248⟩, ⟨21, 1, 561147, 354294⟩⟩,
    ⟨⟨769215, 497664, 787676554, 509607936⟩, ⟨14, 2, 576911, 373248⟩, ⟨21, 1, 547615, 354294⟩⟩,
    ⟨⟨842943, 497664, 863174026, 509607936⟩, ⟨14, 2, 632207, 373248⟩, ⟨21, 1, 600103, 354294⟩⟩,
    ⟨⟨549055, 497664, 35139466, 31850496⟩, ⟨10, 0, 308843, 279936⟩, ⟨12, 9, 488047, 442368⟩⟩,
    ⟨⟨803455, 497664, 2193969034, 1358954496⟩, ⟨24, 1, 571991, 354294⟩, ⟨21, 0, 762655, 472392⟩⟩,
    ⟨⟨659455, 497664, 600250618, 452984832⟩, ⟨24, 1, 469475, 354294⟩, ⟨24, 1, 469475, 354294⟩⟩,
    ⟨⟨918655, 497664, 470351242, 254803968⟩, ⟨14, 0, 775115, 419904⟩, ⟨20, 1, 654003, 354294⟩⟩,
    ⟨⟨638143, 497664, 36303274, 28311552⟩, ⟨8, 0, 425429, 331776⟩, ⟨20, 1, 454303, 354294⟩⟩,
    ⟨⟨804031, 497664, 45740458, 28311552⟩, ⟨8, 0, 536021, 331776⟩, ⟨20, 1, 572401, 354294⟩⟩,
    ⟨⟨969919, 497664, 55177642, 28311552⟩, ⟨8, 0, 646613, 331776⟩, ⟨20, 1, 690499, 354294⟩⟩,
    ⟨⟨518383, 497664, 943689610, 905969664⟩, ⟨25, 1, 369045, 354294⟩, ⟨21, 0, 328040, 314928⟩⟩,
    ⟨⟨1295551, 995328, 82915210, 63700992⟩, ⟨10, 0, 728747, 559872⟩, ⟨12, 9, 1151599, 884736⟩⟩,
    ⟨⟨4442139, 2985984, 224629642, 150994944⟩, ⟨9, 0, 3948568, 2654208⟩, ⟨14, 11, 3119855, 2097152⟩⟩,
    ⟨⟨5935131, 2985984, 300127114, 150994944⟩, ⟨9, 0, 5275672, 2654208⟩, ⟨14, 11, 4168431, 2097152⟩⟩,
    ⟨⟨5235291, 2985984, 264737674, 150994944⟩, ⟨9, 0, 4653592, 2654208⟩, ⟨14, 11, 3676911, 2097152⟩⟩,
    ⟨⟨5831835, 2985984, 1179614602, 603979776⟩, ⟨12, 1, 5183853, 2654208⟩, ⟨23, 1, 5535687, 2834352⟩⟩,
    ⟨⟨5437567, 2985984, 348004234, 191102976⟩, ⟨10, 0, 3058631, 1679616⟩, ⟨12, 9, 4833391, 2654208⟩⟩,
    ⟨⟨3944575, 2985984, 252452746, 191102976⟩, ⟨10, 0, 2218823, 1679616⟩, ⟨12, 9, 3506287, 2654208⟩⟩,
    ⟨⟨25460763, 17915904, 15449968522, 10871635968⟩, ⟨10, 7, 23842543, 16777216⟩, ⟨18, 15, 23842543, 16777216⟩⟩,
    ⟨⟨31087359, 17915904, 2096030026, 1207959552⟩, ⟨24, 21, 29111527, 16777216⟩, ⟨18, 2, 23315519, 13436928⟩⟩,
    ⟨⟨21031039, 17915904, 1345986442, 1146617856⟩, ⟨10, 0, 11829959, 10077696⟩, ⟨12, 9, 18694255, 15925248⟩⟩,
    ⟨⟨25510015, 17915904, 1632640906, 1146617856⟩, ⟨10, 0, 14349383, 10077696⟩, ⟨12, 9, 22675567, 15925248⟩⟩,
    ⟨⟨1760731975, 1289945088, 2641097962, 1934917632⟩, ⟨1, 0, 1320548981, 967458816⟩, ⟨14, 7, 1671319803, 1224440064⟩⟩
  ]


theorem catalog_size : catalog.length = 52 := rfl

set_option maxRecDepth 100000 in
theorem catalog_valid : catalog.all valid = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem catalog_distinct : (catalog.map Entry.request).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every displayed request passes the first two selection rules. -/
theorem catalog_new : catalog.all (fun e =>
    SourcePriceReduction.keep e.request && !(ForwardSourceReduction.forwardTest 30 e.request)) = true := by
  decide +kernel

abbrev row5755 : RequestRay := ⟨975903, 497664, 650602, 331776⟩

theorem covered_row5755 : covered catalog row5755 = true := by decide +kernel

open private lookup_from_reader from Collatz.Community.Ledger.TriplingFullHorizonPaperPruning

set_option maxRecDepth 120000 in
theorem paper_row5755 : TriplingMersenneSupport.paperRequests[5755]? = some row5755 := by
  unfold TriplingMersenneSupport.paperRequests
  rw [show 5755 = 2+5753 by decide, lookup_from_reader]
  · rfl
  · intro k n bits
    induction k generalizing n bits with
    | zero => rfl
    | succ k ih => exact congrArg Nat.succ (ih _ _)

abbrev prior := SourcePriceReduction.retained.filter (fun r => !(ForwardSourceReduction.forwardTest 30 r))
abbrev remaining := prior.filter (fun r => !(covered catalog r))
def Support (B : ℕ) : Prop := sparse Nat.size remaining B = true

theorem source_rule : SourceRule remaining :=
  filtered_source_rule catalog catalog_valid
    (ForwardSourceReduction.filter_sourceRule SourcePriceReduction.retained_sourceRule 30)

theorem bounds : RayBounds remaining 196609 := by
  intro r mem
  exact SourcePriceReduction.retained_bounds r (List.mem_filter.mp (List.mem_filter.mp mem).1).1

theorem support_sub {B : ℕ} (hit : Support B) : sparse Nat.size prior B = true := by
  obtain ⟨r, mem, live⟩ := List.any_eq_true.mp hit
  exact List.any_eq_true.mpr ⟨r, (List.mem_filter.mp mem).1, live⟩

open TriplingUnpaidSparseResidual (Meet meet_of_convergence meet_sound)
open OneFamilyChainEndToEnd (reachesOne_shortcut_invariant)

theorem collatz_iff_meet :
    (∀ n, 0 < n → ReachesOne n) ↔ ∀ B, 0 < B → Support B → Meet B := by
  constructor
  · intro all B pos _
    exact meet_of_convergence (all _ pos) (all _ (by omega))
  · intro meetings n pos
    apply (constant_of_sparse (fuel := Nat.size) source_rule bounds reachesOne_shortcut_invariant
      (fun B pb active => meet_sound reachesOne_shortcut_invariant (meetings B pb active)) n pos).mpr
    exact (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

theorem original_step_iff_meet : OneFamilyChainEndToEnd.StepOnS ↔ ∀ B, 0 < B → Support B → Meet B :=
  OneFamilyPaperSourceRule.collatz_iff_stepOnS.symm.trans collatz_iff_meet

#print axioms catalog_valid
#print axioms catalog_distinct
#print axioms catalog_new
#print axioms paper_row5755
#print axioms filtered_source_rule
#print axioms original_step_iff_meet
end CollatzConjecture.MixedAffineSourceRule
