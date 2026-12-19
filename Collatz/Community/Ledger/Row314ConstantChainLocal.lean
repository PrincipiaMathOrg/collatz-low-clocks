import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.Row314FloorSourceJointFrontier

/-! Port of `Row314ConstantChainContacts.lean` from note n-e7d5b04710
(SHA-256 a2db9c9f708ff76b925affaa3d12ce255f8136c5e0f4d649cedcba4c389b270e)
and `Row314PointSpecialization.lean` from note n-998a21d73b
(SHA-256 42c1cac08980b7c1315b1da14980e58acbc147525d90b11b69c97c6a1775148c),
both by kelvinleung, plus the downstream `Local` contact lemma for
lean-7d950341348a. Changes from the originals: `#print axioms` lines
removed; the two files are combined in one module. -/

namespace CollatzConjecture.Row314ConstantChainContacts

open AffineHelperChain (Chain chainOK)
open ThreeHeightSixGateCertificates (Form endpoint upper value)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 0
set_option maxRecDepth 15000

def constantChain (c i j : ℕ) : Chain := ⟨⟨c,0⟩,i,[],j⟩

theorem constantChain_valid_iff {c i j : ℕ} (positive : 0 < c) :
    (constantChain c i j).Valid ↔ shortcutStep^[i] c = shortcutStep^[j] (9*c-1) := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,path⟩ := h
    have e := of_decide_eq_true path
    exact congrArg Form.constant e
  · intro contact
    have formEq : endpoint (⟨c,0⟩ : Form) i = endpoint (upper (⟨c,0⟩ : Form)) j := by
      show (⟨shortcutStep^[i] c, shortcutSlope i c * (0 / 2^i)⟩ : Form) =
        ⟨shortcutStep^[j] (9*c-1), shortcutSlope j (9*c-1) * (0 / 2^j)⟩
      simp only [Nat.zero_div, Nat.mul_zero]
      rw [contact]
    exact ⟨positive, dvd_zero _, dvd_zero _, rfl, decide_eq_true formEq⟩

theorem constantChain_small (c i j : ℕ) : (constantChain c i j).Small := rfl

theorem meets_of_empty {C : Chain} (valid : C.Valid) (empty : C.hops = []) (t : ℕ) :
    ∃ i j, shortcutStep^[i] (value C.caller t) = shortcutStep^[j] (9*value C.caller t-1) := by
  obtain ⟨positive,cl,cr,_,path⟩ := valid
  have equal : endpoint C.caller C.startClock = endpoint (upper C.caller) C.endClock := by
    rw [empty] at path
    exact of_decide_eq_true path
  have upperPrecise : 2^C.endClock ∣ (upper C.caller).slope := by
    change 2^C.endClock ∣ 9*C.caller.slope
    exact dvd_mul_of_dvd_right cr 9
  refine ⟨C.startClock,C.endClock,?_⟩
  rw [← upper_value C.caller t positive, endpoint_value C.caller C.startClock t cl,
    endpoint_value (upper C.caller) C.endClock t upperPrecise, equal]

private theorem cycle_pair_ne (t : ℕ) : shortcutStep^[t] 1 ≠ shortcutStep^[t] 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show shortcutStep 1 = 2 by decide, show shortcutStep 2 = 1 by decide]
    exact Ne.symm ih

theorem eightyTwo_unequal_clock_contact : (constantChain 82 70 89).Valid := by
  apply (constantChain_valid_iff (by decide)).mpr
  decide

theorem eightyTwo_no_equal_clock_contact (t : ℕ) :
    shortcutStep^[t] 82 ≠ shortcutStep^[t] 737 := by
  by_cases small : t < 89
  · exact (show ∀ s : Fin 89, shortcutStep^[s.val] 82 ≠ shortcutStep^[s.val] 737 by decide +kernel)
      ⟨t,small⟩
  · have address : t = (t-89)+89 := by omega
    conv_lhs => rw [address]
    conv_rhs => rw [address]
    rw [Function.iterate_add_apply, Function.iterate_add_apply,
      show shortcutStep^[89] 82 = 2 by decide, show shortcutStep^[89] 737 = 1 by decide]
    exact Ne.symm (cycle_pair_ne (t-89))

end CollatzConjecture.Row314ConstantChainContacts

namespace CollatzConjecture.Row314PointSpecialization

open AffineHelperChain (Chain Hop chainOK)
open ThreeHeightSixGateCertificates (Form endpoint upper value)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- The constant form recording one physical value of an affine form. -/
def freezeForm (f : Form) (z : ℕ) : Form := ⟨value f z,0⟩

def freezeHop (h : Hop) (z : ℕ) : Hop := ⟨freezeForm h.form z,h.backwards,h.inClock,h.outClock⟩

def freezeChain (C : Chain) (z : ℕ) : Chain :=
  ⟨freezeForm C.caller z,C.startClock,C.hops.map (fun h => freezeHop h z),C.endClock⟩

@[simp] theorem value_freeze (f : Form) (z u : ℕ) :
    value (freezeForm f z) u = value f z := by simp [freezeForm,value]

private theorem positive_value {f : Form} (pos : 0 < f.constant) (z : ℕ) : 0 < value f z := by
  exact pos.trans_le (Nat.le_add_right _ _)

private theorem upper_freeze {f : Form} (pos : 0 < f.constant) (z : ℕ) :
    upper (freezeForm f z) = freezeForm (upper f) z := by
  change (⟨9*value f z-1,9*0⟩ : Form) = ⟨value (upper f) z,0⟩
  simp only [upper_value f z pos, Nat.mul_zero]

private theorem endpoint_freeze (f : Form) (i z : ℕ) (precise : 2^i ∣ f.slope) :
    endpoint (freezeForm f z) i = freezeForm (endpoint f i) z := by
  have h := endpoint_value f i z precise
  rw [freezeForm, freezeForm]
  change ⟨shortcutStep^[i] (value f z), shortcutSlope i (value f z) * (0 / 2^i)⟩ =
    (⟨value (endpoint f i) z,0⟩ : Form)
  simp [h]

private theorem upper_precision {f : Form} {i : ℕ} (h : 2^i ∣ f.slope) : 2^i ∣ (upper f).slope :=
  dvd_mul_of_dvd_right h 9

private theorem hop_valid {h : Hop} (valid : h.Valid) (z : ℕ) : (freezeHop h z).Valid := by
  exact ⟨positive_value valid.1 z,dvd_zero _,dvd_zero _⟩

private theorem entry_freeze {h : Hop} (valid : h.Valid) (z : ℕ) :
    (freezeHop h z).entry = freezeForm h.entry z := by
  cases hb : h.backwards
  · simpa [freezeHop,Hop.entry,hb] using endpoint_freeze h.form h.inClock z valid.2.1
  · simp only [freezeHop,Hop.entry,hb,ite_true]
    rw [upper_freeze valid.1,endpoint_freeze _ _ _ (upper_precision valid.2.1)]

private theorem exit_freeze {h : Hop} (valid : h.Valid) (z : ℕ) :
    (freezeHop h z).exit = freezeForm h.exit z := by
  cases hb : h.backwards
  · simp only [freezeHop,Hop.exit,hb,Bool.false_eq_true,ite_false]
    rw [upper_freeze valid.1,endpoint_freeze _ _ _ (upper_precision valid.2.2)]
  · simpa [freezeHop,Hop.exit,hb] using endpoint_freeze h.form h.outClock z valid.2.2

private theorem freeze_path (z : ℕ) : ∀ (hops : List Hop) (x y : Form),
    (hops.all fun h => decide h.Valid) = true → chainOK x hops y = true →
    chainOK (freezeForm x z) (hops.map (fun h => freezeHop h z)) (freezeForm y z) = true := by
  intro hops
  induction hops with
  | nil =>
    intro x y _ path
    have same : x = y := of_decide_eq_true path
    rw [same]
    exact decide_eq_true rfl
  | cons h rest ih =>
    intro x y all path
    obtain ⟨validH,validRest⟩ := Bool.and_eq_true_iff.mp all
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp path
    have checked : h.Valid := of_decide_eq_true validH
    have same : x = h.entry := of_decide_eq_true first
    refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
    · rw [decide_eq_true_eq, entry_freeze checked, same]
    · rw [exit_freeze checked]
      exact ih h.exit y validRest tail

theorem freeze_valid {C : Chain} (valid : C.Valid) (z : ℕ) : (freezeChain C z).Valid := by
  obtain ⟨pos,cl,cr,all,path⟩ := valid
  refine ⟨positive_value pos z,dvd_zero _,dvd_zero _,?_,?_⟩
  · apply List.all_eq_true.mpr
    intro h mem
    obtain ⟨original,inC,rfl⟩ := List.mem_map.mp mem
    exact decide_eq_true (hop_valid (of_decide_eq_true (List.all_eq_true.mp all original inC)) z)
  · change chainOK (endpoint (freezeForm C.caller z) C.startClock)
      (C.hops.map (fun h => freezeHop h z)) (endpoint (upper (freezeForm C.caller z)) C.endClock) = true
    rw [endpoint_freeze _ _ _ cl,upper_freeze pos,endpoint_freeze _ _ _ (upper_precision cr)]
    exact freeze_path z C.hops _ _ all path

theorem freeze_small {C : Chain} (small : C.Small) (z : ℕ) : (freezeChain C z).Small := by
  apply List.all_eq_true.mpr
  intro h mem
  obtain ⟨original,inC,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,lt,residue⟩ := C.small_values small z original inC
  exact decide_eq_true ⟨lt,Nat.le_refl 0,residue,rfl⟩

end CollatzConjecture.Row314PointSpecialization

namespace CollatzConjecture.Row314ConstantChainLocal

open ThreeHeightSixGateCertificates (value)
open Row314FloorSourceJointFrontier (Local Stalled)
open Row314NestedSiblingRule (Mark)

/-- A positive unequal-clock contact gives a literal `Local` at every
source triple, witnessed by the constant empty chain at parameter zero. -/
theorem local_of_contact {h j v c i k : ℕ} (positive : 0 < c)
    (contact : shortcutStep^[i] c = shortcutStep^[k] (9*c-1)) :
    Local h j v c := by
  refine ⟨Row314ConstantChainContacts.constantChain c i k, 0, ?_, ?_, ?_, ?_⟩
  · simp [Row314ConstantChainContacts.constantChain, value]
  · exact (Row314ConstantChainContacts.constantChain_valid_iff positive).mpr contact
  · exact Row314ConstantChainContacts.constantChain_small c i k
  · intro g hg
    simp [Row314ConstantChainContacts.constantChain] at hg

/-- At a marked caller, an unequal-clock contact excludes `Stalled`:
the unmarked disjunct fails by `Mark`, and every marked disjunct fails
because `Local` holds at its source triple. -/
theorem not_stalled_of_mark_contact {extra : ℕ → Prop} {c i k : ℕ}
    (mark : Mark extra c) (positive : 0 < c)
    (contact : shortcutStep^[i] c = shortcutStep^[k] (9*c-1)) :
    ¬ Stalled extra c := by
  rintro (⟨notMark, _⟩ | ⟨_, h, j, v, _, noLocal⟩)
  · exact notMark mark
  · exact noLocal (local_of_contact (h := h) (j := j) (v := v) positive contact)

/-- Contrapositive: a stalled marked caller has no unequal-clock contact.
The converse at a least mark (leastness forcing every `Local` chain
empty) is not proved here. -/
theorem no_contact_of_stalled_mark {extra : ℕ → Prop} {c : ℕ}
    (stalled : Stalled extra c) (mark : Mark extra c) (positive : 0 < c) :
    ∀ i k : ℕ, shortcutStep^[i] c ≠ shortcutStep^[k] (9*c-1) :=
  fun i k contact => not_stalled_of_mark_contact mark positive contact stalled

end CollatzConjecture.Row314ConstantChainLocal
