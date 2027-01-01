import Collatz.Community.Ledger.HeightTwoChainKernel

namespace CollatzConjecture.HeightTwoDiscountedGate
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Form Gate Leaf value upper endpoint connects Avoids)
open CollatzConjecture.HeightTwoChainKernel (source gateValid ordinary)
open private avoids_at mod_val endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 2200000

/-- Second gate kind: a unit donor (`1 mod 9`, slope `0 mod 9`) that may be up
to `160` times the caller termwise. Payment is sound only under the explicit
discount hypothesis carried by `gate_receipt2`/`pay2` (see `discount_of_le`
for a sufficient literal form). No discount for any actual donor class is
asserted here. -/
def gateValidDiscounted (caller : Form) (g : Gate) : Prop :=
  0<g.form.constant ∧ 2^g.clocks∣g.form.slope ∧ g.form.constant%9=1 ∧
    g.form.slope%9=0 ∧ g.form.constant<160*caller.constant ∧
    g.form.slope≤160*caller.slope

instance (caller : Form) (g : Gate) : Decidable (gateValidDiscounted caller g) := by
  unfold gateValidDiscounted
  infer_instance

/-- Either gate kind: the landed ordinary kind, or a discounted unit donor. -/
def gateValid2 (caller : Form) (g : Gate) : Prop :=
  gateValid caller g ∨ gateValidDiscounted caller g

instance (caller : Form) (g : Gate) : Decidable (gateValid2 caller g) := by
  unfold gateValid2
  infer_instance

/-- `HeightTwoChainKernel.valid` with `gateValid2` in place of `gateValid`. -/
def valid2 (l : Leaf) : Prop :=
  0<l.period ∧ l.seed<l.period ∧ 2^l.clocks∣(source l).slope ∧
    (l.gates.all fun g => decide (gateValid2 (source l) g))=true ∧
    connects (endpoint (source l) l.clocks) l.gates (endpoint (upper (source l)) l.clocks)=true

instance (l : Leaf) : Decidable (valid2 l) := by
  unfold valid2
  infer_instance

private theorem ordinary_at2 {f : Form} (h : ordinary f) (k : ℕ) :
    W (value f k)=81000*value f k ∧ value f k%9=1 := by
  rcases h with ⟨a,b,c⟩|⟨a,b⟩
  · have row := mod_val f k 144 91 a b
    have other := avoids_at c k
    change value f k%128≠43 at other
    exact ⟨HeightTwoLiteralPrice.donor (Or.inl ⟨row,other⟩),by omega⟩
  · have row := mod_val f k 576 244 a b
    exact ⟨HeightTwoLiteralPrice.donor (Or.inr row),by omega⟩

private theorem gate_price_ord {caller : Form} {g : Gate} (valid : gateValid caller g) (k : ℕ) :
    81000*value g.form k<16384000*value caller k := by
  obtain ⟨_,_,_,base,slope⟩ := valid
  calc
    _ = 81000*g.form.constant+(81000*g.form.slope)*k := by unfold value;ring
    _ < 16384000*caller.constant+(16384000*caller.slope)*k :=
      Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right k slope)
    _ = _ := by unfold value;ring

/-- The literal discount `W c ≤ c` at every parameter implies the explicit
termwise discount hypothesis used below (`160 * W c ≤ 16384000 * c`). -/
theorem discount_of_le {caller : Form} {g : Gate}
    (h : ∀ k, W (value g.form k) ≤ value g.form k) :
    ∀ k, gateValidDiscounted caller g →
      160 * W (value g.form k) ≤ 16384000 * value g.form k := by
  intro k _
  have hk := h k
  omega

/-- Receipt for either gate kind: the donor form value is positive, `1 mod 9`,
and strictly cheaper than the caller at the caller tariff, given the caller's
price equation and (for discounted gates) the explicit discount hypothesis. -/
theorem gate_receipt2 {caller : Form} {g : Gate} (valid : gateValid2 caller g)
    (disc : ∀ k, gateValidDiscounted caller g →
      160 * W (value g.form k) ≤ 16384000 * value g.form k) (k : ℕ)
    (cost : W (value caller k)=16384000*value caller k) :
    0<value g.form k ∧ value g.form k%9=1 ∧
      W (value g.form k)<W (value caller k) := by
  rcases valid with hord|hdisc
  · have hord' := hord
    obtain ⟨pos,_,row,_,_⟩ := hord
    obtain ⟨paid,unit⟩ := ordinary_at2 row k
    have price := gate_price_ord hord' k
    refine ⟨by unfold value;omega,unit,?_⟩
    rw [paid,cost]
    exact price
  · have hdisc' := hdisc
    obtain ⟨pos,_,hunit,hflat,hconst,hslope⟩ := hdisc
    have hval9 : value g.form k%9=1 := mod_val g.form k 9 1 hunit hflat
    have hlt : value g.form k < 160*value caller k := by
      have h := Nat.add_lt_add_of_lt_of_le hconst (Nat.mul_le_mul_right k hslope)
      unfold value
      have e : (160:ℕ)*(caller.constant+caller.slope*k)
          = 160*caller.constant+(160*caller.slope)*k := by ring
      rw [e]
      exact h
    have hdisc160 := disc k hdisc'
    refine ⟨by unfold value;omega,hval9,?_⟩
    rw [cost]
    omega

private theorem gate_label2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {caller : Form} {g : Gate} (valid : gateValid2 caller g)
    (disc : ∀ k, gateValidDiscounted caller g →
      160 * W (value g.form k) ≤ 16384000 * value g.form k) {k : ℕ}
    (cost : W (value caller k)=16384000*value caller k)
    (below : TriplingAgreementBelowWith W P (value caller k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  obtain ⟨posv,unit,receipt⟩ := gate_receipt2 valid disc k cost
  have hposfit : 0<g.form.constant ∧ 2^g.clocks∣g.form.slope := by
    rcases valid with h|h
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.1,h.2.1⟩
  obtain ⟨pos,fit⟩ := hposfit
  have q := below (value g.form k) posv unit receipt
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=k) pos fit
  have both := lo.symm.trans (q.trans hi)
  cases flip : g.backwards
  · simpa [Gate.entry,Gate.exit,flip] using both
  · simpa [Gate.entry,Gate.exit,flip] using both.symm

private theorem chain_label2 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {caller : Form} {gs : List Gate} {left right : Form}
    (paid : gs.all (fun g => decide (gateValid2 caller g))=true)
    (disc : ∀ (g : Gate) (k : ℕ), gateValidDiscounted caller g →
      160 * W (value g.form k) ≤ 16384000 * value g.form k)
    (link : connects left gs right=true) {k : ℕ}
    (cost : W (value caller k)=16384000*value caller k)
    (below : TriplingAgreementBelowWith W P (value caller k)) :
    P (value left k) ↔ P (value right k) := by
  induction gs generalizing left with
  | nil =>
    have eq : left=right := of_decide_eq_true link
    rw [eq]
  | cons g gs ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp paid
    obtain ⟨e,t⟩ := Bool.and_eq_true_iff.mp link
    have eq : left=g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_label2 inv (of_decide_eq_true h₁) (fun k hk => disc g k hk) cost below).trans (ih h₂ t)

/-- Every landed-kernel-valid leaf is `valid2`-valid: ordinary gates are
valid2 gates via the left injection. -/
theorem valid2_of_valid {l : Leaf} (ok : CollatzConjecture.HeightTwoChainKernel.valid l) :
    valid2 l := by
  obtain ⟨a,b,c,d,e⟩ := ok
  refine ⟨a,b,c,?_,e⟩
  rw [List.all_eq_true] at d ⊢
  intro g hg
  have h1 : gateValid (source l) g := of_decide_eq_true (d g hg)
  show decide (gateValid2 (source l) g) = true
  rw [decide_eq_true_eq]
  exact Or.inl h1

/-- Pay analogue for `valid2`: under the explicit termwise discount
hypothesis for every discounted gate in the chain, the caller label agrees
with `1`. The discount hypothesis is not proved here for any actual donor. -/
theorem pay2 {l : Leaf} (ok : valid2 l) (k : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (value (source l) k))
    (disc : ∀ (g : Gate) (j : ℕ), gateValidDiscounted (source l) g →
      160 * W (value g.form j) ≤ 16384000 * value g.form j) :
    Q P (value (source l) k) := by
  have cost : W (value (source l) k)=16384000*value (source l) k := by
    rw [CollatzConjecture.HeightTwoChainKernel.source_at,HeightTwoLiteralPrice.price]
  obtain ⟨_,_,fit,paid,word⟩ := ok
  have pos : 0<(source l).constant := by change 0<946+1152*l.seed;omega
  obtain ⟨a,b⟩ := endpoints_labels inv (k:=k) pos fit
  exact a.trans ((chain_label2 inv paid disc word cost below).trans b.symm)

/-- Pay analogue for landed-kernel-valid leaves (ordinary gates only); the
discount hypothesis is vacuous for the label transfer but kept explicit. -/
theorem pay2_of_valid {l : Leaf} (ok : CollatzConjecture.HeightTwoChainKernel.valid l) (k : ℕ)
    {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (value (source l) k))
    (disc : ∀ (g : Gate) (j : ℕ), gateValidDiscounted (source l) g →
      160 * W (value g.form j) ≤ 16384000 * value g.form j) :
    Q P (value (source l) k) :=
  pay2 (valid2_of_valid ok) k inv below disc

#print axioms gate_receipt2
#print axioms valid2_of_valid
#print axioms pay2
end CollatzConjecture.HeightTwoDiscountedGate
