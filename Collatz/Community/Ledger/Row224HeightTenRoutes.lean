import Collatz.Community.Ledger.ThreeRow224Height10Ternary
import Collatz.Community.Ledger.Row224Height10SingleGate
import Collatz.Community.Ledger.OriginalTernarySlopeMeeting

/-! Exact normal forms, cheaper returns and ordinary orbit bounds on row 224 at height ten. -/

namespace CollatzConjecture.Row224HeightTenNormal

open Function

def parent (t : ℕ) : ℕ := 69652+73728*t
def index (t : ℕ) : ℕ := 241+256*t
def cofactor (t : ℕ) : ℕ := 17+18*t
def lower (t : ℕ) : ℕ := 689+729*t
def upper (t : ℕ) : ℕ := 27*lower t-8

theorem coordinates (t : ℕ) :
    parent t=244+288*index t ∧ 56+72*index t=2^10*cofactor t ∧ cofactor t%2=1 := by
  unfold parent index cofactor
  constructor <;> omega

/-- The normal form covers every physical row-224 input of exact height ten. -/
theorem exact_entrance {k n : ℕ} (height : 56+72*k=2^10*n) (odd : n%2=1) :
    ∃ t, k=index t ∧ n=cofactor t ∧ 244+288*k=parent t := by
  have phase : n%18=17 := by omega
  let t := n/18
  have nform : n=cofactor t := by
    unfold cofactor t
    simpa only [phase] using (Nat.mod_add_div n 18).symm
  refine ⟨t, ?_, nform, ?_⟩
  · unfold index
    unfold cofactor at nform
    omega
  · unfold parent
    unfold cofactor at nform
    omega

/-- The same thirteen clocks reach the normalized pair throughout the height. -/
theorem iterates (t : ℕ) :
    shortcutStep^[13] (parent t)=lower t ∧
      shortcutStep^[13] (9*parent t-1)=upper t := by
  have form₁ : parent t=69652+2^13*(9*t) := by unfold parent; omega
  have form₂ : 9*parent t-1=626867+2^13*(81*t) := by unfold parent; omega
  have slope₁ : shortcutSlope 13 69652=81 := by decide +kernel
  have slope₂ : shortcutSlope 13 626867=243 := by decide +kernel
  constructor
  · rw [form₁, shortcutIterate_add_pow, ThreeRow224Height10Ternary.r17.r1.1, slope₁]
    unfold lower
    omega
  · rw [form₂, shortcutIterate_add_pow, ThreeRow224Height10Ternary.r17.r2.1, slope₂]
    unfold upper lower
    omega

private theorem along {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (hp x).trans (ih (shortcutStep x))

theorem callback_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ) :
    (P (parent t) ↔ P (9*parent t-1)) ↔ (P (lower t) ↔ P (upper t)) := by
  have lo := along hp 13 (parent t)
  have hi := along hp 13 (9*parent t-1)
  rw [(iterates t).1] at lo
  rw [(iterates t).2] at hi
  exact iff_congr lo hi

def PhysicalFamily (W : ℕ → ℕ) : Prop :=
  ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ k n, 56+72*k=2^10*n → n%2=1 →
      TriplingAgreementBelowWith W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))

def NormalFamily (W : ℕ → ℕ) : Prop :=
  ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ t, TriplingAgreementBelowWith W P (parent t) →
      (P (lower t) ↔ P (upper t))

/-- Normalization preserves the physical caller and its budget at any rank. -/
theorem family_iff (W : ℕ → ℕ) : PhysicalFamily W ↔ NormalFamily W := by
  constructor
  · intro physical P hp t below
    apply (callback_iff hp t).mp
    obtain ⟨form,height,odd⟩ := coordinates t
    rw [form] at below ⊢
    exact physical hp (index t) (cofactor t) height odd below
  · intro normalized P hp k n height odd below
    obtain ⟨t,_,_,form⟩ := exact_entrance height odd
    rw [form] at below ⊢
    exact (callback_iff hp t).mpr (normalized hp t below)

/-- The 27 possible entries modulo (3^9) correspond exactly to (t mod 27). -/
theorem phase27 (t : ℕ) : lower t%19683=689+729*(t%27) := by
  let r := t%27
  have form : lower t=(689+729*r)+19683*(t/27) := by
    have split := Nat.mod_add_div t 27
    dsimp only [lower,r]
    omega
  have bound : 689+729*r<19683 := by
    have small : r<27 := Nat.mod_lt _ (by decide)
    omega
  rw [form, ThreeRow224Height10Ternary.mod_fact _ _ _ _ (by decide), Nat.mod_eq_of_lt bound]

#print axioms exact_entrance
#print axioms iterates
#print axioms family_iff
#print axioms phase27

end CollatzConjecture.Row224HeightTenNormal

namespace CollatzConjecture.Row224HeightTenRecurrence

open Function TriplingNineStackedThree
open Row224HeightTenNormal (parent lower upper callback_iff coordinates)
open private scaled224 from Collatz.Community.Ledger.ThreeLow224RankWindow
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank

private theorem orbit_label {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x)) (i x : ℕ) :
    P x↔P (shortcutStep^[i] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact (hp x).trans (ih (shortcutStep x))

private theorem parent_bottom (t : ℕ) : Bottom (parent t) := by
  refine .inl ?_
  rw [(coordinates t).1]
  omega

/-- A normalized return pays the source whenever the current rank orders the
two physical callers strictly. -/
theorem pay_recurrence_at {W : ℕ → ℕ} {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x))
    {t s i j : ℕ} (smaller : W (parent s)<W (parent t))
    (lo : shortcutStep^[i] (lower t)=lower s)
    (hi : shortcutStep^[j] (upper t)=upper s)
    (below : TriplingAgreementBelowWith W P (parent t)) :
    P (parent t)↔P (9*parent t-1) := by
  have paid := below (parent s) (by unfold parent; omega) (by unfold parent; omega) smaller
  have l := orbit_label hp i (lower t)
  have u := orbit_label hp j (upper t)
  rw [lo] at l
  rw [hi] at u
  exact (callback_iff hp t).mpr (l.trans (((callback_iff hp s).mp paid).trans u.symm))

theorem pay_recurrence {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x))
    {t s i j : ℕ} (smaller : s<t)
    (lo : shortcutStep^[i] (lower t)=lower s)
    (hi : shortcutStep^[j] (upper t)=upper s)
    (below : TriplingAgreementBelowWith rank P (parent t)) :
    P (parent t)↔P (9*parent t-1) := by
  refine pay_recurrence_at hp ?_ lo hi below
  rw [ThreeOriginalPrices.rank_bottom _ (parent_bottom s),
    ThreeOriginalPrices.rank_bottom _ (parent_bottom t)]
  unfold parent
  omega

theorem recurrence12 (q : ℕ) :
    shortcutStep^[12] (lower (1665+4096*q))=lower (32+81*q) ∧
      shortcutStep^[12] (upper (1665+4096*q))=upper (32+81*q) := by
  have form₁ : lower (1665+4096*q)=1214474+2^12*(729*q) := by unfold lower; omega
  have form₂ : upper (1665+4096*q)=32790790+2^12*(19683*q) := by unfold upper lower; omega
  have seed₁ : shortcutStep^[12] 1214474=24017 ∧ shortcutSlope 12 1214474=81 := by decide +kernel
  have seed₂ : shortcutStep^[12] 32790790=648451 ∧ shortcutSlope 12 32790790=81 := by decide +kernel
  constructor
  · rw [form₁,shortcutIterate_add_pow,seed₁.1,seed₁.2]
    unfold lower
    omega
  · rw [form₂,shortcutIterate_add_pow,seed₂.1,seed₂.2]
    unfold upper lower
    omega

theorem recurrence16 (q : ℕ) :
    shortcutStep^[16] (lower (61458+65536*q))=lower (2050+2187*q) ∧
      shortcutStep^[16] (upper (61458+65536*q))=upper (2050+2187*q) := by
  have form₁ : lower (61458+65536*q)=44803571+2^16*(729*q) := by unfold lower; omega
  have form₂ : upper (61458+65536*q)=1209696409+2^16*(19683*q) := by unfold upper lower; omega
  have seed₁ : shortcutStep^[16] 44803571=1495139 ∧ shortcutSlope 16 44803571=2187 := by decide +kernel
  have seed₂ : shortcutStep^[16] 1209696409=40368745 ∧ shortcutSlope 16 1209696409=2187 := by decide +kernel
  constructor
  · rw [form₁,shortcutIterate_add_pow,seed₁.1,seed₁.2]
    unfold lower
    omega
  · rw [form₂,shortcutIterate_add_pow,seed₂.1,seed₂.2]
    unfold upper lower
    omega

theorem paid12 {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x)) (q : ℕ)
    (below : TriplingAgreementBelowWith rank P (parent (1665+4096*q))) :
    P (parent (1665+4096*q)) ↔ P (9*parent (1665+4096*q)-1) :=
  pay_recurrence hp (by omega : 32+81*q<1665+4096*q) (recurrence12 q).1 (recurrence12 q).2 below

theorem paid16 {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x)) (q : ℕ)
    (below : TriplingAgreementBelowWith rank P (parent (61458+65536*q))) :
    P (parent (61458+65536*q)) ↔ P (9*parent (61458+65536*q)-1) :=
  pay_recurrence hp (by omega : 2050+2187*q<61458+65536*q) (recurrence16 q).1 (recurrence16 q).2 below

private theorem wallet_bounds (t : ℕ) :
    81000*parent t ≤ ThreeLow224RankWindow.W 1 (parent t) ∧
      ThreeLow224RankWindow.W 1 (parent t) ≤ 128000*parent t := by
  obtain ⟨form, height, odd⟩ := coordinates t
  have no11 : ¬((2:ℕ)^11 ∣ 56+72*Row224HeightTenNormal.index t) := by
    rintro ⟨w,eq⟩
    omega
  have no19 := fun h => no11 ((by decide : (2:ℕ)^11∣2^19).trans h)
  have no39 := fun h => no19 ((by decide : (2:ℕ)^19∣2^39).trans h)
  rw [form, scaled224 1 _ no39, low224 _ no19, residueRank_224]
  split <;> omega

private theorem ordered_wallet {s t : ℕ} (small : 128000*parent s < 81000*parent t) :
    ThreeLow224RankWindow.W 1 (parent s) < ThreeLow224RankWindow.W 1 (parent t) :=
  ((wallet_bounds s).2.trans_lt small).trans_le (wallet_bounds t).1

theorem paid12_W1 {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x)) (q : ℕ)
    (below : TriplingAgreementBelowWith (ThreeLow224RankWindow.W 1) P (parent (1665+4096*q))) :
    P (parent (1665+4096*q)) ↔ P (9*parent (1665+4096*q)-1) :=
  pay_recurrence_at hp (ordered_wallet (by unfold parent; omega)) (recurrence12 q).1 (recurrence12 q).2 below

theorem paid16_W1 {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x)) (q : ℕ)
    (below : TriplingAgreementBelowWith (ThreeLow224RankWindow.W 1) P (parent (61458+65536*q))) :
    P (parent (61458+65536*q)) ↔ P (9*parent (61458+65536*q)-1) :=
  pay_recurrence_at hp (ordered_wallet (by unfold parent; omega)) (recurrence16 q).1 (recurrence16 q).2 below

/-- The two same-height returns, tested directly on the physical row index. -/
def Selected (k : ℕ) : Prop := k%1048576=426481 ∨ k%16777216=15733489

instance (k : ℕ) : Decidable (Selected k) := by
  unfold Selected
  infer_instance

theorem callback_W1 {P : ℕ→Prop} (hp : ∀ x, P x↔P (shortcutStep x))
    (k : ℕ) (hit : Selected k)
    (below : TriplingAgreementBelowWith (ThreeLow224RankWindow.W 1) P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  rcases hit with first | second
  · let q := k/1048576
    have shape : k=Row224HeightTenNormal.index (1665+4096*q) := by
      have rep := Nat.mod_add_div k 1048576
      rw [first] at rep
      dsimp only [q,Row224HeightTenNormal.index]
      omega
    rw [shape,← (coordinates _).1] at below ⊢
    exact paid12_W1 hp q below
  · let q := k/16777216
    have shape : k=Row224HeightTenNormal.index (61458+65536*q) := by
      have rep := Nat.mod_add_div k 16777216
      rw [second] at rep
      dsimp only [q,Row224HeightTenNormal.index]
      omega
    rw [shape,← (coordinates _).1] at below ⊢
    exact paid16_W1 hp q below

def recurrenceResidues : List ℕ :=
  [1665,5761,9857,13953,18049,22145,26241,30337,34433,38529,42625,46721,50817,54913,59009,63105,61458]

theorem disjoint_returns (k : ℕ) : ¬(k%1048576=426481 ∧ k%16777216=15733489) := by omega

theorem raw_coverage (t : ℕ) :
    Selected (Row224HeightTenNormal.index t) ↔ t%65536 ∈ recurrenceResidues := by
  unfold Selected Row224HeightTenNormal.index recurrenceResidues
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem raw_residue_count : recurrenceResidues.Nodup ∧ recurrenceResidues.length=17 := by
  decide

#print axioms paid12
#print axioms paid16
#print axioms paid12_W1
#print axioms paid16_W1
#print axioms callback_W1
#print axioms raw_coverage

end CollatzConjecture.Row224HeightTenRecurrence

namespace CollatzConjecture.Row224Height10Adjacent

open Function Row224Height10SingleGate EvenCoverActualParent
open private donorPrice sourcePrice from Collatz.Community.Ledger.Row224Height10SingleGate

def A (v : ℕ) : ℕ := 38278+177147*v

theorem donor_admitted (t : ℕ) : C t%9=1 ↔ t%9=1 := by
  unfold C
  omega

theorem donor_row303 (t : ℕ) : C t%144=91 ↔ t%9=1 := by
  unfold C
  omega

theorem donor_eligible (t : ℕ) :
    (0<C t ∧ C t%9=1 ∧ W (C t)<W (B t)) ↔ t%9=1 := by
  constructor
  · exact fun h => (donor_admitted t).mp h.2.1
  · intro h
    have form : t=1+9*(t/9) := by omega
    have wc : W (C t)=81000*C t := by rw [form,donorPrice]
    have smaller : C t<B t := by unfold C B; omega
    refine ⟨by unfold C; omega,(donor_admitted t).mpr h,?_⟩
    rw [wc]
    exact (Nat.mul_lt_mul_of_pos_left smaller (by decide)).trans_le (sourcePrice t)

theorem clock13 (v : ℕ) :
    shortcutStep^[13] (B (1+9*v))=1418+6561*v ∧
    shortcutStep^[13] (C (1+9*v))=1418+6561*v ∧
    shortcutStep^[13] (9*B (1+9*v)-1)=A v ∧
    shortcutStep^[13] (9*C (1+9*v)-1)=A v+1 := by
  have b : B (1+9*v)=143380+2^13*(81*v) := by unfold B; omega
  have c : C (1+9*v)=15931+2^13*(9*v) := by unfold C; omega
  have ub : 9*B (1+9*v)-1=1290419+2^13*(729*v) := by rw [b]; omega
  have uc : 9*C (1+9*v)-1=143378+2^13*(81*v) := by rw [c]; omega
  rw [ub,uc,b,c,shortcutIterate_add_pow,shortcutIterate_add_pow,
    shortcutIterate_add_pow,shortcutIterate_add_pow]
  simp only [show shortcutStep^[13] 143380=1418 by decide,
    show shortcutStep^[13] 15931=1418 by decide,
    show shortcutStep^[13] 1290419=38278 by decide,
    show shortcutStep^[13] 143378=38279 by decide,
    show shortcutSlope 13 143380=81 by decide,
    show shortcutSlope 13 15931=729 by decide,
    show shortcutSlope 13 1290419=243 by decide,
    show shortcutSlope 13 143378=2187 by decide]
  unfold A
  omega

/-- At the same height-10 caller and the same common rank, the full
t = 1 mod 9 slice reduces to comparison of translated adjacent values. -/
theorem callback_iff_adjacent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (v : ℕ) (below : TriplingAgreementBelowWith W P (B (1+9*v))) :
    (P (B (1+9*v)) ↔ P (9*B (1+9*v)-1)) ↔ (P (A v) ↔ P (A v+1)) := by
  have along (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨lo,lc,hi,hc⟩ := clock13 v
  obtain ⟨pos,unit,price⟩ := (donor_eligible (1+9*v)).mpr (by omega)
  have bond : P (C (1+9*v)) ↔ P (9*C (1+9*v)-1) :=
    below _ pos unit price
  have b : P (B (1+9*v)) ↔ P (A v+1) := calc
    _ ↔ P (1418+6561*v) := by simpa only [lo] using along 13 (B (1+9*v))
    _ ↔ P (C (1+9*v)) := by simpa only [lc] using (along 13 (C (1+9*v))).symm
    _ ↔ P (9*C (1+9*v)-1) := bond
    _ ↔ _ := by simpa only [hc] using along 13 (9*C (1+9*v)-1)
  have ub : P (9*B (1+9*v)-1) ↔ P (A v) := by
    simpa only [hi] using along 13 (9*B (1+9*v)-1)
  exact ⟨fun cb => ub.symm.trans (cb.symm.trans b),
    fun cb => b.trans (cb.symm.trans ub.symm)⟩

#print axioms callback_iff_adjacent

end CollatzConjecture.Row224Height10Adjacent

namespace CollatzConjecture.Row224Height10Adjacent

open Function EvenCoverActualParent Row224Height10SingleGate

/-- A meeting of the adjacent trajectories on a whole dyadic progression. -/
def chart (d v : ℕ) : Bool :=
  decide (shortcutStep^[d] (A v)=shortcutStep^[d] (A v+1) ∧
    shortcutSlope d (A v)=shortcutSlope d (A v+1))

theorem chart_meet (d v : ℕ) (checked : chart d (v%2^d)=true) :
    shortcutStep^[d] (A v)=shortcutStep^[d] (A v+1) := by
  let r := v%2^d
  let q := v/2^d
  have form : v=r+2^d*q := (Nat.mod_add_div v _).symm
  have lo : A v=A r+2^d*(177147*q) := by
    conv_lhs => rw [form]
    unfold A
    ring
  have hi : A v+1=(A r+1)+2^d*(177147*q) := by omega
  have ok : shortcutStep^[d] (A r)=shortcutStep^[d] (A r+1) ∧
      shortcutSlope d (A r)=shortcutSlope d (A r+1) := of_decide_eq_true checked
  rw [hi,lo,shortcutIterate_add_pow,shortcutIterate_add_pow,ok.1,ok.2]

private theorem walk {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (hp x).trans (ih (shortcutStep x))

/-- At any chosen horizon this decidable test removes the entire chart.
The source condition selects the height-ten row index of the adjacent branch. -/
def Dyadic (d k : ℕ) : Prop :=
  k%2304=497 ∧ chart d ((k/2304)%2^d)=true

instance (d k : ℕ) : Decidable (Dyadic d k) := by unfold Dyadic; infer_instance

theorem dyadic_paid {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (d k : ℕ) (hit : Dyadic d k)
    (below : TriplingAgreementBelowWith W P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  let v := k/2304
  obtain ⟨phase,checked⟩ := hit
  have form : 244+288*k=B (1+9*v) := by unfold B v; omega
  rw [form] at below ⊢
  apply (callback_iff_adjacent hp v below).mpr
  exact (walk hp d _).trans ((chart_meet d v checked) ▸ (walk hp d _).symm)

/-- Exactly 351 of the 1024 residue classes pass the ten-step chart. -/
theorem count10 : ((List.range 1024).filter (chart 10)).length=351 := by decide +kernel

#print axioms dyadic_paid
#print axioms count10

end CollatzConjecture.Row224Height10Adjacent

namespace CollatzConjecture.Row224HeightTenNormal

open Function

/-- Every prescribed mixed prefix in the physical height-ten family contains
a whole finer dyadic cylinder with one common ordinary meeting clock. -/
theorem refine_physical (h c l r₀ : ℕ) :
    ∃ r z : ℕ, ∀ m,
      let t := r₀+3^h*(c+2^l*(z+2^r*m))
      shortcutStep^[13+l+r] (parent t) =
        shortcutStep^[13+l+r] (9*parent t-1) := by
  obtain ⟨r,z,hit⟩ := OriginalTernarySlopeMeeting.refine_address
    (lower r₀) (upper r₀) (6+h) (9+h) c l
  refine ⟨r,z,?_⟩
  intro m
  let w := c+2^l*(z+2^r*m)
  let t := r₀+3^h*w
  change shortcutStep^[13+l+r] (parent t) =
    shortcutStep^[13+l+r] (9*parent t-1)
  have lo : lower t = lower r₀+3^(6+h)*w := by
    simp only [lower,t,pow_add]
    ring
  have up (x : ℕ) : upper x=18595+19683*x := by unfold upper lower; omega
  have hi : upper t = upper r₀+3^(9+h)*w := by
    simp only [up,t,pow_add]
    ring
  have shift (x : ℕ) : shortcutStep^[13+l+r] x =
      shortcutStep^[l+r] (shortcutStep^[13] x) := by
    rw [show 13+l+r=l+r+13 by omega, iterate_add_apply]
  rw [shift, shift, (iterates t).1, (iterates t).2, lo, hi]
  exact hit m

end CollatzConjecture.Row224HeightTenNormal

/-! Ordinary orbit bounds on an unbounded family of exact-height-ten parents. -/
namespace CollatzConjecture.Row224HeightTenCofinalOrbit

open Function

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

def exponent (s : ℕ) := 837+54*s
def parent (s : ℕ) := 2^(exponent s)-36844

private theorem full (s : ℕ) : parent s + 36844 = 2^(exponent s) := by
  apply Nat.sub_add_cancel
  exact (by decide : 36844 ≤ (2:ℕ)^837).trans
    (Nat.pow_le_pow_right (by decide) (by unfold exponent; omega))

theorem progression (s : ℕ) : ∃ q, parent s=1470484+5308416*q := by
  have phase : (2:ℕ)^(exponent s)%5308416=1507328 := by
    induction s with
    | zero => decide +kernel
    | succ s ih =>
      rw [show exponent (s+1)=exponent s+54 by unfold exponent; omega, pow_add, Nat.mul_mod, ih]
      decide +kernel
  have eqn := full s
  exact ⟨parent s/5308416, by omega⟩

theorem cofinal (M : ℕ) : ∃ s, M<parent s := by
  refine ⟨M+36845, ?_⟩
  have h := Nat.lt_two_pow_self (n:=exponent (M+36845))
  have eqn := full (M+36845)
  unfold exponent at *
  omega

private def seed := (2:ℕ)^64-36844
private abbrev T := shortcutStep

private theorem lifts (s j : ℕ) (hj : j≤64) :
    ∃ m, parent s = seed+2^j*m ∧
      T^[j] (parent s)=T^[j] seed+shortcutSlope j seed*m ∧
      T^[j] (9*parent s-1)=T^[j] (9*seed-1)+9*shortcutSlope j (9*seed-1)*m := by
  let v := 2^(exponent s-64)-1
  have pos := Nat.two_pow_pos (exponent s-64)
  have e : 64+(exponent s-64)=exponent s := by unfold exponent; omega
  have form : parent s=seed+2^64*v := by
    have power : (2:ℕ)^64*(v+1)=2^(exponent s) := by
      rw [show v+1=2^(exponent s-64) by dsimp [v]; omega, ← pow_add, e]
    rw [Nat.mul_add, Nat.mul_one] at power
    have h := full s
    unfold seed
    omega
  let m := 2^(64-j)*v
  have f : parent s = seed+2^j*m := by
    dsimp only [m]; rw [←Nat.mul_assoc, ←pow_add, Nat.add_sub_of_le hj, form]
  refine ⟨m,f,?_,?_⟩
  · rw [f,shortcutIterate_add_pow]
  · have u : 9*parent s-1=(9*seed-1)+2^j*(9*m) := by
      rw [f, Nat.mul_add, show 9*(2^j*m)=2^j*(9*m) by ring]
      have p : 0<9*seed := by decide
      omega
    rw [u, shortcutIterate_add_pow]
    ring

private def prefixCheck (j : ℕ) : Bool :=
  let x := T^[j] seed
  let y := T^[j] (9*seed-1)
  let l := shortcutSlope j seed
  let r := 9*shortcutSlope j (9*seed-1)
  decide (2<y ∧ seed≤2^64*y ∧ 2^j≤2^64*r ∧
    ((x<y ∧ l≤r) ∨ (y<x ∧ r≤l)))

private theorem prefix_ok : (List.range 65).all prefixCheck = true := by decide +kernel

private theorem early (s j : ℕ) (hj : j≤64) :
    let b := parent s
    let y := T^[j] (9*b-1)
    2<y ∧ b≤2^64*y ∧ T^[j] b ≠ y := by
  obtain ⟨m,f,lo,hi⟩ := lifts s j hj
  obtain ⟨pos,base,slope,order⟩ := of_decide_eq_true
    (List.all_eq_true.mp prefix_ok j (List.mem_range.mpr (by omega)))
  dsimp only
  rw [lo,hi]
  refine ⟨by omega,?_,?_⟩
  · rw [f,Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right m slope)
  · rcases order with ⟨x,h⟩ | ⟨x,h⟩
    · exact (Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right m h)).ne
    · exact (Nat.add_lt_add_of_lt_of_le x (Nat.mul_le_mul_right m h)).ne'

/-- During an odd run the larger arm stays ahead of every smaller arm. -/
private theorem odd_lead (n w x y : ℕ) (wp : 0<w) (form : y+1=2^n*w) (lead : x<y) :
    ∀ j≤n, T^[j] x < T^[j] y ∧ y ≤ T^[j] y := by
  induction n generalizing w x y with
  | zero =>
    intro j hj
    have h : j=0 := by omega
    subst j
    exact ⟨lead, le_rfl⟩
  | succ n ih =>
    let u := 2^n*w
    have eq : y+1=2*u := by rw [form,pow_succ]; dsimp [u]; ring
    have up : 0<u := Nat.mul_pos (Nat.two_pow_pos _) wp
    have sy : T y+1=3*u := by
      simp only [T,shortcutStep,Nat.even_iff]
      split <;> omega
    have next : T x<T y := by
      unfold T shortcutStep at ⊢
      simp only [Nat.even_iff]; split <;> split <;> omega
    have ystep : y≤T y := by omega
    intro j hj
    cases j with
    | zero => exact ⟨lead,le_rfl⟩
    | succ j =>
      have nf : T y+1=2^n*(3*w) := by rw [sy]; dsimp only [u]; ring
      obtain ⟨a,b⟩ := ih (3*w) (T x) (T y) (by omega) nf next j (by omega)
      exact ⟨a,ystep.trans b⟩

private theorem at64 (s : ℕ) :
    T^[64] (parent s) < T^[64] (9*parent s-1) ∧
    T^[64] (9*parent s-1)+1=2^(exponent s-64)*(9*3^34) := by
  obtain ⟨m,form,lo,hi⟩ := lifts s 64 (by decide)
  have ord : T^[64] seed < T^[64] (9*seed-1) := by decide +kernel
  have coeff : shortcutSlope 64 seed ≤ 9*shortcutSlope 64 (9*seed-1) := by decide +kernel
  constructor
  · rw [lo,hi]; exact Nat.add_lt_add_of_lt_of_le ord (Nat.mul_le_mul_right m coeff)
  · have sum := full s
    rw [form, show seed+2^64*m+36844=2^64*(m+1) by unfold seed; omega,
      show exponent s=64+(exponent s-64) by unfold exponent; omega, pow_add] at sum
    have hm := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 64) sum
    rw [hi,←hm]
    have one : T^[64] (9*seed-1)+1=9*3^34 := by decide +kernel
    have many : 9*shortcutSlope 64 (9*seed-1)=9*3^34 := by decide +kernel
    rw [many,Nat.add_mul]
    omega

theorem bounds (s j : ℕ) (hj : j ≤ max 768 (parent s).log2) :
    let b := parent s
    let y := shortcutStep^[j] (9*b-1)
    2<y ∧ b≤2^64*y ∧ shortcutStep^[j] b ≠ y := by
  by_cases small : j≤64
  · exact early s j small
  have pos : 0<parent s := by obtain ⟨q,h⟩ := progression s; omega
  have log : (parent s).log2<exponent s := (Nat.log2_lt pos.ne').mpr (by have h:=full s; omega)
  have cap : j ≤ exponent s := hj.trans (max_le (by unfold exponent; omega) log.le)
  obtain ⟨lead,form⟩ := at64 s
  obtain ⟨lt,grow⟩ := odd_lead _ _ _ _ (by decide) form lead (j-64) (by omega)
  rw [← iterate_add_apply, ← iterate_add_apply, show j-64+64=j by omega] at lt
  rw [← iterate_add_apply, show j-64+64=j by omega] at grow
  obtain ⟨yp,old,_⟩ := early s 64 (by decide)
  exact ⟨yp.trans_le grow,old.trans (Nat.mul_le_mul_left _ grow),lt.ne⟩

#print axioms bounds

end CollatzConjecture.Row224HeightTenCofinalOrbit
