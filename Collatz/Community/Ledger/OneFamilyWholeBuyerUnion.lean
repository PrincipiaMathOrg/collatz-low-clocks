import Collatz.Community.Ledger.OneFamilySparse14567
import Collatz.Community.Ledger.OneFamilySparse14750
import Collatz.Community.Ledger.OneFamilySourcePathReduction

namespace CollatzConjecture.OneFamilyWholeBuyerUnion

open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)
open TriplingFullHorizonResidual (Residual4)
open TriplingOneFamilySparseRequests (Q)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- A pair lists the buyer residue and its ordinary common clock. -/
def sheets : List (ℕ × ℕ) :=
  [(6394,16), (103162,20), (249738,18), (343946,20),
   (1650506,24), (3067786,22), (4094282,25), (4116362,23),
   (6990154,23), (7607034,23), (10407818,24), (13898490,24),
   (30857866,25), (31379338,25), (56023690,26), (221986698,28)]

private def test (w : ℕ × ℕ) : Bool :=
  decide (0 < w.1 ∧ shortcutStep^[w.2] w.1 = shortcutStep^[w.2] (9*w.1-1) ∧
    shortcutSlope w.2 w.1 = 9*shortcutSlope w.2 (9*w.1-1))

private theorem checked : sheets.all test = true := by decide +kernel

/-- Each entry works on the full binary residue class, with no source restriction. -/
theorem contact {a h : ℕ} (mem : (a,h) ∈ sheets) (u : ℕ) :
    shortcutStep^[h] (a+2^h*u) = shortcutStep^[h] (9*(a+2^h*u)-1) := by
  have ok := List.all_eq_true.mp checked (a,h) mem
  change decide (0<a ∧ shortcutStep^[h] a = shortcutStep^[h] (9*a-1) ∧
    shortcutSlope h a = 9*shortcutSlope h (9*a-1)) = true at ok
  obtain ⟨pa,base,slope⟩ := of_decide_eq_true ok
  have form : 9*(a+2^h*u)-1 = (9*a-1)+2^h*(9*u) := by
    rw [Nat.mul_add, show 9*(2^h*u)=2^h*(9*u) by ac_rfl]
    omega
  rw [form,shortcutIterate_add_pow,shortcutIterate_add_pow,base,slope]
  ac_rfl

/-- Explicit ordinary mergers or either of the two purchases at the original rank. -/
def Settled (c : ℕ) : Prop :=
  (∃ w ∈ sheets, ∃ u : ℕ, c=w.1+2^w.2*u) ∨
  (∃ u, c=OneFamilySparse14567.buyer u) ∨ (∃ u, c=OneFamilySparse14750.buyer u)

/-- The literal buyer base and stride of the 26 original direct request rows. -/
def directForms : List (ℕ × ℕ) :=
  [(138515194,84934656), (440301898,301989888), (232002298,150994944),
   (175379194,150994944), (250876666,150994944), (455425930,254803968),
   (538521418,301989888), (2270616202,1811939328), (2950093450,1811939328),
   (418303882,301989888), (333369226,301989888), (314494858,301989888),
   (4516953994,2415919104), (600250618,452984832), (871288714,603979776),
   (1173278602,603979776), (1038788938,679477248), (748605322,603979776),
   (1050595210,603979776), (2162413450,1811939328), (12538272394,10871635968),
   (17974090378,10871635968), (18653567626,10871635968), (5767417738,3623878656),
   (6975377290,3623878656), (15449968522,10871635968)]

private def fits (r w : ℕ × ℕ) : Bool :=
  decide (r.1 % 2^w.2=w.1 ∧ r.2 % 2^w.2=0)

private theorem direct_fits : directForms.all (fun r => sheets.any (fits r)) = true := by
  decide +kernel

/-- Every natural cofactor in each literal physical progression belongs to the union. -/
theorem direct_rows {a d : ℕ} (mem : (a,d) ∈ directForms) (v : ℕ) : Settled (a+d*v) := by
  obtain ⟨w,hw,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp direct_fits (a,d) mem)
  rcases w with ⟨r,h⟩
  change decide (a%2^h=r ∧ d%2^h=0)=true at ok
  obtain ⟨ra,rd⟩ := of_decide_eq_true ok
  have eq1 := Nat.mod_add_div a (2^h)
  have eq2 := Nat.mod_add_div d (2^h)
  rw [ra] at eq1
  rw [rd,Nat.zero_add] at eq2
  refine Or.inl ⟨(r,h),hw,a/2^h+(d/2^h)*v,?_⟩
  change a+d*v = r+2^h*(a/2^h+(d/2^h)*v)
  rw [Nat.mul_add, ←Nat.add_assoc, eq1, ←Nat.mul_assoc, eq2]

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (n h : ℕ) : P n ↔ P (shortcutStep^[h] n) := by
  induction h generalizing n with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (ih _)

/-- The original wallet at the buyer suffices for the entire explicit union. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ}
    (hit : Settled c) (below : TriplingAgreementBelowWith V P c) : Q P c := by
  rcases hit with ⟨⟨a,h⟩,mem,u,rfl⟩ | ⟨u,rfl⟩ | ⟨u,rfl⟩
  · let b := a+2^h*u
    have eqn : shortcutStep^[h] b = shortcutStep^[h] (9*b-1) := contact mem u
    exact ((along inv b h).trans (eqn ▸ (along inv (9*b-1) h).symm))
  · exact OneFamilySparse14567.pay inv u below
  · exact OneFamilySparse14750.pay inv u below

/-- Simultaneous removal at the original fourth-residual interface. -/
theorem residual : StepOn Residual4 ↔ StepOn (fun c => Residual4 c ∧ ¬Settled c) := by
  constructor
  · intro all P inv c pos kept guard below
    exact all P inv c pos kept guard.1 below
  · intro rest P inv c pos kept guard below
    by_cases hit : Settled c
    · exact pay inv hit below
    · exact rest P inv c pos kept ⟨guard,hit⟩ below

/-- The same cut can also omit every original smaller same-source path. -/
theorem residual_paths : StepOn Residual4 ↔ StepOn (fun c =>
    (Residual4 c ∧ ¬Settled c) ∧ ¬OneFamilySourcePathReduction.HasPath c) :=
  residual.trans (OneFamilySourcePathReduction.residual_iff _)


open TriplingOneFamilySparseRequests (RequestRay sparse_of_request drops)
open TriplingShortAncestorResidual (search)
open TriplingMersenneSupport (chunks paperRequests)

private def sampleRow : RequestRay := ⟨964455,497664,493801354,254803968⟩

set_option maxRecDepth 100000 in
private theorem sample_mem : sampleRow ∈ TriplingMersenneSupport.paperRequests :=
  by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    have valid : 61 < chunks.length := by decide +kernel
    refine ⟨chunks[61]!, ?_, ?_⟩
    · rw [getElem!_pos _ 61 valid]
      exact List.getElem_mem ..
    · decide +kernel


private theorem sample_kept : TriplingMersenneSupport.S 493801354 := by
  change TriplingMersenneSupport.S (TriplingOneFamilySparseRequests.parent sampleRow 0)
  apply sparse_of_request sample_mem (t:=0) (by decide)
  · decide +kernel
  · change drops 964455 (Nat.size 964455) 964455=false
    decide +kernel

private theorem far_miss (B d x : ℕ)
    (far : 3^d*(B/196609+1) < 2^d*(x+1)) : search B d x = false := by
  induction d generalizing x with
  | zero =>
    change decide (0<x ∧ 196609*x≤B) = false
    simp only [pow_zero, one_mul] at far
    exact decide_eq_false (by omega)
  | succ d ih =>
    have unaff : ¬(0<x ∧ 196609*x≤B) := by
      intro hp
      have le : x+1 ≤ B/196609+1 := by omega
      have bad := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (d+1)) le
      omega
    change (decide (0<x ∧ 196609*x≤B) || search B d (2*x) ||
      (decide (x%3=2) && search B d ((2*x-1)/3))) = false
    have hf : 3*(3^d*(B/196609+1)) < 2^d*(2*(x+1)) := by
      convert far using 1 <;> rw [pow_succ] <;> ring
    have even : 3*(3^d*(B/196609+1)) < 3*(2^d*(2*x+1)) := by
      calc _ < _ := hf
           _ ≤ 2^d*(3*(2*x+1)) := Nat.mul_le_mul_left _ (by omega)
           _ = _ := by ring
    rw [decide_eq_false unaff, ih (2*x) (by omega)]
    by_cases e : x%3=2
    · have odd : 3*(3^d*(B/196609+1)) < 3*(2^d*((2*x-1)/3+1)) := by
        calc _ < _ := hf
             _ = _ := by rw [show 2*(x+1) = 3*((2*x-1)/3+1) by omega]; ring
      rw [ih ((2*x-1)/3) (by omega)]
      simp
    · rw [decide_eq_false e]
      rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem sample_r4 : Residual4 493801354 := by
  let B : ℕ := 493801354
  let k : ℕ := 3429176
  have choice : 493801354 / 144 = k := by decide +kernel
  have bx : 10+144*k=B := by decide +kernel
  have ub : ResistantTwoBlockNative.forwardCheck B (9*B-1) = false := by decide +kernel
  have bank : TriplingExactWordDecision.bank B (6*B-1)=false := by decide +kernel
  have upper : search B (B.log2+1) (9*B-1)=false :=
    far_miss _ _ _ (by decide +kernel)
  have limited : TriplingSymmetricResidual.clock B = B.log2+1 := by decide +kernel
  have anc := TriplingShortAncestorResidual.reverse_search_eq B (9*B-1)
  rw [upper] at anc
  change TriplingFullHorizonResidual.test4 (493801354/144) = false
  rw [choice]
  change (((((_ || _) && (ResistantTwoBlockNative.forwardCheck (10+144*k) (9*(10+144*k)-1) ||
      TriplingExactWordDecision.bank (10+144*k) (6*(10+144*k)-1))) ||
      (_ && TriplingShortAncestorResidual.shortAncestor (10+144*k) (9*(10+144*k)-1))) ||
      (_ && search (10+144*k) (TriplingSymmetricResidual.clock (10+144*k)) (9*(10+144*k)-1))) ||
      (_ && search (10+144*k) ((10+144*k).log2+1) (9*(10+144*k)-1))) = false
  rw [bx,ub,bank,←anc,limited,upper]
  simp


/-- A true fourth-residual buyer outside all 28 literal progressions hits the larger dyadic sheet. -/
theorem guarded_example :
    TriplingMersenneSupport.S 493801354 ∧ Residual4 493801354 ∧
    shortcutStep^[22] 493801354 = 6951926 ∧ shortcutStep^[22] (9*493801354-1) = 6951926 ∧
    ((directForms ++ [(10112720842,6879707136),(3681657226,2415919104)]).all
       (fun r => decide (493801354 < r.1 ∨ 493801354 % r.2 ≠ r.1 % r.2))) = true :=
  ⟨sample_kept,sample_r4,by decide +kernel,by decide +kernel,by decide +kernel⟩

end CollatzConjecture.OneFamilyWholeBuyerUnion
