import Collatz.Community.Ledger.Row314NonseedQuarterTransfer
import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314MiddleFloorEightAnchor
open private Form Gate Form.mk Form.constant Form.slope Gate.mk Gate.form Gate.clocks Gate.backwards
  Q value endpoint upper connects Gate.entry Gate.exit selected_gate_iff meeting_label
  selected sideGates
  from Collatz.Community.Ledger.Row314NonseedQuarterTransfer
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
private theorem run (k a s b h t : ℕ) (hd : 2^k ∣ s)
    (base : shortcutStep^[k] a = b) (slope : shortcutSlope k a * (s / 2^k) = h) :
    shortcutStep^[k] (a+s*t) = b+h*t := by
  obtain ⟨q,hq⟩ := hd
  have div : s/2^k=q := by
    rw [hq,Nat.mul_comm,Nat.mul_div_cancel]
    exact Nat.two_pow_pos k
  rw [div] at slope
  rw [show a+s*t=a+2^k*(q*t) by rw [hq]; ring, shortcutIterate_add_pow,base]
  rw [← slope]
  ring

/-- Independent ordinary anchor for the child needed at the original height-two caller. -/
private theorem child_meets (t : ℕ) :
    let l := 29990+131072*t
    let c := 19168884946+880602513408*l
    let e := 15703022087963+68630377364883*t
    shortcutStep^[44] c = e ∧ shortcutStep^[44] (9*c-1) = e := by
  dsimp only
  have lower : 19168884946+880602513408*(29990+131072*t)=26409288545990866+115422332637413376*t := by ring
  have upper : 9*(19168884946+880602513408*(29990+131072*t))-1=237683596913917793+1038800993736720384*t := by omega
  rw [upper,lower]
  constructor <;> exact run 44 _ _ _ _ t (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem child_agreement {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    let c := 19168884946+880602513408*(29990+131072*t)
    P c ↔ P (9*c-1) := by
  have transport (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  dsimp only
  let c := 19168884946+880602513408*(29990+131072*t)
  change P c ↔ P (9*c-1)
  have hl := transport 44 c
  have hr := transport 44 (9*c-1)
  obtain ⟨left,right⟩ := child_meets t
  change shortcutStep^[44] c = _ at left
  change shortcutStep^[44] (9*c-1) = _ at right
  rw [left] at hl
  rw [right] at hr
  exact hl.trans hr.symm

private theorem five_live {b : ℕ} (five : b%2304=2098) : ThreeRow224Price.Live b := by
  have row : b=82+288*(b/288) := by omega
  refine ⟨Or.inr (Or.inr ⟨b/288,row,?_⟩),Or.inr (by omega)⟩
  rintro (⟨u,hu⟩ | ⟨u,hu⟩ | ⟨g,w,eq,_⟩)
  · change 46+162*(b/288)=64*u at hu
    omega
  · change 56+216*(b/288)=128*u at hu
    omega
  · have dv : 256 ∣ 4^(g+11)*w := by
      have h : 4^4 ∣ 4^(g+11) := Nat.pow_dvd_pow 4 (by omega)
      exact dvd_mul_of_dvd_left h w
    obtain ⟨v,hv⟩ := dv
    omega


private theorem fee_one {L b : ℕ} (five : b%2304=2098)
    (exception : b%9437184≠6010930) (hit : Row314JointInterior.Donors b) :
    Row314MiddleFootprints.weight L b=b := by
  have low : Row314LocalizedFootprints.LowDonors b := Or.inr (Or.inl hit)
  have floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b := Or.inl low
  have off : ¬Row314MiddleRaise.Promoted Row314MiddleFootprints.Allowed b :=
    fun h => h.2.2.2.1 floor
  have good : ¬Row314OwnThreeFourFive.Raised b := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  change Row314MiddleRaise.weight _ L b=b
  rw [Row314MiddleRaise.weight_eq off L]
  change Row314TwoFamilyPrice.weight _ _ _ _ _ L b=b
  rw [Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
    ThreeRow314Price.at_open314 (five_live five) (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega),
    Row314StratifiedPrice.of_A _ five good low,Nat.one_mul]
private def Avoids (a b modulus residue : ℕ) : Prop :=
  a%(Nat.gcd b modulus)≠residue%(Nat.gcd b modulus)
private instance (a b modulus residue : ℕ) : Decidable (Avoids a b modulus residue) := by
  unfold Avoids
  infer_instance

private theorem avoids_at {a b modulus residue : ℕ}
    (different : Avoids a b modulus residue) (k : ℕ) :
    (a+b*k)%modulus≠residue := by
  intro e
  let g := Nat.gcd b modulus
  have d1 : g∣b := Nat.gcd_dvd_left b modulus
  have d2 : g∣modulus := Nat.gcd_dvd_right b modulus
  obtain ⟨u,hu⟩ := d1
  apply different
  change a%g=residue%g
  calc
    _ = (a+b*k)%g := by rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    _ = ((a+b*k)%modulus)%g := (Nat.mod_mod_of_dvd _ d2).symm
    _ = _ := by rw [e]

private theorem congruent_at {a b m r : ℕ} (start : a%m=r) (stride : b%m=0) (k : ℕ) :
    (a+b*k)%m=r := by
  obtain ⟨u,hu⟩ := Nat.dvd_of_mod_eq_zero stride
  rw [hu,Nat.mul_assoc,Nat.add_mul_mod_self_left,start]

private def focus : Gate := Gate.mk (Form.mk 6588248645440306 3043362286338048) 34 true
private def before : List Gate := selected :: sideGates.take 7
private def after : List Gate := sideGates.drop 8
private def others : List Gate := sideGates.take 7 ++ sideGates.drop 8
private abbrev parameter (l : ℕ) := 2851+131072*l

private def projectReceipt (r : Row314FootInterior.Receipt) : Gate :=
  Gate.mk (Form.mk r.gate.form.constant r.gate.form.slope) r.gate.clocks r.gate.backwards
private theorem donor {d : Gate} (mem : d∈sideGates) (t : ℕ) :
    Row314JointInterior.Donors (value (Gate.form d) t) := by
  have book : selected::sideGates=Row314JointInterior.b41472_6834.map projectReceipt := rfl
  have dm : d∈Row314JointInterior.b41472_6834.map projectReceipt := by
    rw [←book]
    exact List.mem_cons_of_mem _ mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp dm
  refine ⟨Row314JointInterior.b41472_6834,Row314JointInterior.PathData.b41472_6834Path,r,hr,?_⟩
  simp [value,projectReceipt,Nat.add_mod]

private def checkFee (d : Gate) : Bool := decide
  (((Form.constant (Gate.form d))+(Form.slope (Gate.form d))*2851)%2304=2098 ∧
    ((Form.slope (Gate.form d))*131072)%2304=0 ∧
    Avoids ((Form.constant (Gate.form d))+(Form.slope (Gate.form d))*2851) ((Form.slope (Gate.form d))*131072) 9437184 6010930)
private theorem fees_checked : sideGates.all checkFee=true := by decide +kernel

private theorem side_fee {d : Gate} (mem : d∈sideGates) (l L : ℕ) :
    Row314MiddleFootprints.weight L (value (Gate.form d) (parameter l))=value (Gate.form d) (parameter l) := by
  have cert := of_decide_eq_true (List.all_eq_true.mp fees_checked d mem)
  change (_%2304=2098 ∧ _%2304=0 ∧ Avoids _ _ _ _) at cert
  have eq : value (Gate.form d) (parameter l)=
      ((Form.constant (Gate.form d))+(Form.slope (Gate.form d))*2851)+((Form.slope (Gate.form d))*131072)*l := by
    unfold value parameter
    ring
  apply fee_one
  · rw [eq]
    exact congruent_at cert.1 cert.2.1 l
  · rw [eq]
    exact avoids_at cert.2.2 l
  · exact donor mem _

private def checkSmall (d : Gate) : Bool := decide
  (0<(Form.constant (Gate.form d)) ∧ (Form.constant (Gate.form d))%9=1 ∧ (Form.slope (Gate.form d))%9=0 ∧
   (Form.constant (Gate.form d))<(Form.constant (Gate.form focus)) ∧ (Form.slope (Gate.form d))≤(Form.slope (Gate.form focus)))
private theorem small_checked : others.all checkSmall=true := by decide +kernel

private theorem smaller {d : Gate} (mem : d∈others) (t : ℕ) :
    0<value (Gate.form d) t ∧ value (Gate.form d) t%9=1 ∧ value (Gate.form d) t<value (Gate.form focus) t := by
  have cert := of_decide_eq_true (List.all_eq_true.mp small_checked d mem)
  change (0<(Form.constant (Gate.form d)) ∧ (Form.constant (Gate.form d))%9=1 ∧ (Form.slope (Gate.form d))%9=0 ∧
    (Form.constant (Gate.form d))<(Form.constant (Gate.form focus)) ∧ (Form.slope (Gate.form d))≤(Form.slope (Gate.form focus))) at cert
  obtain ⟨pos,row,flat,base,slope⟩ := cert
  refine ⟨by unfold value; omega,?_,?_⟩
  · simp only [value,Nat.add_mod,Nat.mul_mod,row,flat,Nat.zero_mul,Nat.zero_mod,Nat.add_zero]
  · exact Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right t slope)

/-- The only recursive calls are fourteen fee-one callers strictly below the original height-two parent. -/
theorem floor_eight_anchor_paid {P : ℕ → Prop}
    (inv : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (L j : ℕ) :
    let l := 29990 + 131072 * j
    let g := 8683214126995215154 + 398899581594900627456 * l
    TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P g →
      (P g ↔ P (9 * g - 1)) := by
  dsimp only
  intro below
  let l := 29990+131072*j
  let t := parameter l
  have geq : value (Gate.form focus) t=8683214126995215154+398899581594900627456*l := by
    dsimp [t,parameter,value,focus]
    ring
  change Q P (8683214126995215154+398899581594900627456*l)
  rw [←geq] at below ⊢
  have focus_mem : focus∈sideGates := by simp [sideGates,focus]
  have fw : Row314MiddleFootprints.weight L (value (Gate.form focus) (parameter l))=value (Gate.form focus) (parameter l) := side_fee focus_mem l L
  change Row314MiddleFootprints.weight L (value (Gate.form focus) t)=value (Gate.form focus) t at fw
  have buy (d : Gate) (mem : d∈others) : Q P (value (Gate.form d) t) := by
    have sm := smaller mem t
    have ds : d∈sideGates := by
      rcases List.mem_append.mp mem with left | right
      · exact List.mem_of_mem_take left
      · exact List.mem_of_mem_drop right
    have dw : Row314MiddleFootprints.weight L (value (Gate.form d) (parameter l))=value (Gate.form d) (parameter l) := side_fee ds l L
    change Row314MiddleFootprints.weight L (value (Gate.form d) t)=value (Gate.form d) t at dw
    exact below _ sm.1 sm.2.1 (by rw [dw,fw]; exact sm.2.2)
  have anchor : Q P (value (Gate.form selected) t) := by
    have eq : value (Gate.form selected) t=19168884946+880602513408*(29990+131072*j) := by
      dsimp [value,selected,t,parameter,l]
      ring
    rw [eq]
    exact child_agreement inv j
  have split := selected_gate_iff inv (f:=Form.mk 25856146 11943936)
    (clock:=14) (before:=before) (after:=after) (selected:=focus)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) t
    (fun d mem => by
      rcases List.mem_cons.mp mem with eq | rest
      · subst d; exact anchor
      · exact buy d (List.mem_append_left _ rest))
    (fun d mem => buy d (List.mem_append_right _ mem))
  apply split.mp
  have src : value (Form.mk 25856146 11943936 : Form) t=
      14750664850+19327352832*(1+81*l) := by
    dsimp [value,t,parameter]
    ring
  rw [src]
  exact meeting_label inv 31 _ _ (Row314DirectQuarterMeetings.ray4_subfamily_meet (1+81*l))

#print axioms floor_eight_anchor_paid
end CollatzConjecture.Row314MiddleFloorEightAnchor
