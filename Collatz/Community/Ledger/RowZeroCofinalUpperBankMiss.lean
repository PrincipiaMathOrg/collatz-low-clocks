import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingSparseUpperReceiver
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.RowZeroConditionedContact

/-! A genuine row-zero family with the original upper bank rejected.
The full reverse search for the upper endpoint is a separate test. -/

namespace CollatzConjecture.RowZeroCofinalUpperBankMiss

open Function TriplingPhysicalBitHorizonWords
open RowZeroConditionedContact (parentValue sourceValue pulseValue)
open TriplingSparseWitness (survives)
open private center_excludes_paid_word even_word odd_prefix bank_odds
  from Collatz.Community.Ledger.TriplingFullHorizonResidual
open private residue_for from Collatz.Community.Ledger.TriplingSparseUpperReceiver

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

private theorem no_drop {n y fuel : ℕ} (alive : ∀ i ≤ fuel, n ≤ shortcutStep^[i] y) :
    TriplingOneFamilySparseRequests.drops n fuel y = false := by
  induction fuel generalizing y with
  | zero =>
    have bound : n ≤ y := alive 0 (by decide)
    simp [TriplingOneFamilySparseRequests.drops, not_lt_of_ge bound]
  | succ fuel ih =>
    have bound : n ≤ y := alive 0 (by omega)
    have tail : ∀ i ≤ fuel, n ≤ shortcutStep^[i] (shortcutStep y) := by
      intro i hi
      rw [←iterate_succ_apply]
      exact alive _ (by omega)
    simp [TriplingOneFamilySparseRequests.drops, not_lt_of_ge bound, ih tail]

private theorem quadratic_lt_period {q : ℕ} (large : 10 ≤ q) :
    q*(q+1)+q < 2*3^(q-1) := by
  induction q, large using Nat.le_induction with
  | base => decide
  | succ q large ih =>
      rw [show q+1-1=(q-1)+1 by omega,pow_succ]
      have scale : (q+1)*(q+1+1)+(q+1) ≤ 3*(q*(q+1)+q) := by
        nlinarith [Nat.zero_le (q*q)]
      exact scale.trans_lt (by omega)

/-- If adjacent clock budgets are both smaller than the phase period,
some precision exceeds the entire allowed clock window. -/
theorem phase_miss_of_period (centre q0 : ℕ) (budget : ℕ → ℕ)
    (positive : 0 < q0)
    (gaps : ∀ q ≥ q0, max (budget q) (budget (q+1)) < 2*3^(q-1)) :
    ∃ q ≥ q0, ∀ d ≤ budget q, ¬ 3^q ∣ 2^d*centre+1 := by
  classical
  by_contra! all
  have exists_phase (i : ℕ) :
      ∃ d ≤ budget (q0+i), 3^(q0+i) ∣ 2^d*centre+1 :=
    all (q0+i) (by omega)
  choose d hd phase using exists_phase
  have equal_next (i : ℕ) : d i=d (i+1) := by
    let q := q0+i
    have phaseNext : 3^q ∣ 2^(d (i+1))*centre+1 :=
      (Nat.pow_dvd_pow 3 (by dsimp [q]; omega)).trans (phase (i+1))
    have gap := gaps q (by dsimp [q]; omega)
    have maxLeft : d i ≤ max (budget q) (budget (q+1)) := (hd i).trans (le_max_left _ _)
    have maxRight : d (i+1) ≤ max (budget q) (budget (q+1)) := by
      exact (by simpa only [q, Nat.add_assoc] using hd (i+1) :
        d (i+1) ≤ budget (q+1)).trans (le_max_right _ _)
    have unique {a b : ℕ} (ab : a ≤ b) (cap : b ≤ max (budget q) (budget (q+1)))
        (pa : 3^q ∣ 2^a*centre+1) (pb : 3^q ∣ 2^b*centre+1) : a=b := by
      by_contra ne
      have period := TriplingSpectrumAudit.common_phase_period ab (by dsimp [q]; omega : 0 < q) pa pb
      have bound := Nat.le_of_dvd (by omega : 0 < b-a) period
      omega
    rcases le_total (d i) (d (i+1)) with before | after
    · exact unique before maxRight (phase i) phaseNext
    · exact (unique after maxLeft phaseNext (phase i)).symm
  have constant (i : ℕ) : d i=d 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (equal_next i).symm.trans ih
  let M := 2^(d 0)*centre+1
  have divides : 3^(q0+M) ∣ M := by
    simpa only [constant M, M] using phase M
  have upper := Nat.le_of_dvd (by dsimp [M]; omega : 0 < M) divides
  have lower := Nat.lt_pow_self (n:=q0+M) (by decide : 1 < 3)
  omega

theorem unbounded_no_phase (centre slope intercept lower : ℕ) :
    ∃ q ≥ lower, ∀ d ≤ slope*q+intercept, ¬ 3^q ∣ 2^d*centre+1 := by
  let q0 := max lower (slope+intercept+10)
  have lower0 : lower ≤ q0 := le_max_left _ _
  have scale0 : slope+intercept+10 ≤ q0 := le_max_right _ _
  obtain ⟨q,ge,miss⟩ := phase_miss_of_period centre q0
    (fun s => slope*s+intercept) (by omega) (by
      intro q hq
      apply max_lt
      · have mono := Nat.add_le_add_right
          (Nat.mul_le_mul_left slope (Nat.le_succ q)) intercept
        refine mono.trans_lt ?_
        refine (Nat.add_le_add (Nat.mul_le_mul_right (q+1) (by omega : slope ≤ q))
          (by omega : intercept ≤ q)).trans_lt ?_
        exact quadratic_lt_period (by omega)
      · refine (Nat.add_le_add (Nat.mul_le_mul_right (q+1) (by omega : slope ≤ q))
          (by omega : intercept ≤ q)).trans_lt ?_
        exact quadratic_lt_period (by omega))
  exact ⟨q,lower0.trans ge,miss⟩

/-- The exact bank rejects at the original wallet and target, assuming
the finite phase window at the small positive centre. -/
theorem upper_bank_miss {B q cap : ℕ} (large : 10 ≤ B)
    (centre : 6*B-1 ≡ 59 [MOD 3^q]) (size : (B+1).log2 ≤ cap)
    (miss : ∀ d ≤ cap, ¬ 3^q ∣ 2^d*59+1) :
    TriplingExactWordDecision.bank B (6*B-1)=false := by
  let Z := 6*B-1
  have bound : B ≤ Z := by dsimp [Z]; omega
  change TriplingExactWordDecision.bank B Z = false
  cases result : TriplingExactWordDecision.bank B Z
  · rfl
  change TriplingExactWordDecision.bank B Z=true at result
  obtain ⟨d,p,u,y,up,yp,dy,ter,pay⟩ :=
    (TriplingExactWordDecision.bank_iff bound).mp result
  by_cases few : p ≤ q
  · have source : y=2^p*u-1 := by omega
    have finish : 3^p*u-1=2^d*Z := by omega
    have tail : Route (List.replicate d false) (3^p*u-1) Z := by
      rw [finish]
      exact even_word Z d
    have route := odd_prefix p u up tail
    rw [←source] at route
    have excluded := center_excludes_paid_word (by decide : 0 < 59) (by decide : 59 < 196609)
      (by dsimp [Z]; omega : 59 ≤ Z) centre (by rw [bank_odds]; exact few) yp (pay.trans bound) route
    exact excluded.elim
  · have ⟨small,limited⟩ := TriplingExactWordDecision.bounds bound up yp dy ter pay
    have divides : 3^q ∣ 2^d*Z+1 :=
      (Nat.pow_dvd_pow 3 (by omega : q ≤ p)).trans ⟨u,ter.symm⟩
    have transfer := ((centre.mul_left (2^d)).add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr divides)
    exact (miss d (small.le.trans (limited.trans size))
      (Nat.modEq_zero_iff_dvd.mp transfer)).elim

private theorem longer_address (H L : ℕ) :
    ∃ v, let t := 17+3^(H+5)*v
         2^L ∣ t ∧ 2^L ≤ t ∧ t < 2*2^L*3^(H+5) := by
  let A := 3^(H+5)
  let D := 2^L
  have Ap : 0 < A := by dsimp [A]; positivity
  have Dp : 0 < D := by dsimp [D]; positivity
  have cop : A.Coprime D :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨r,small,divides⟩ := residue_for A D 17 Dp cop
  have cA : 17 < A := by
    dsimp [A]
    rw [pow_add]
    have p : 0 < (3:ℕ)^H := by positivity
    norm_num
    omega
  refine ⟨r+D,?_⟩
  change D ∣ 17+A*(r+D) ∧ D ≤ 17+A*(r+D) ∧ 17+A*(r+D) < 2*D*A
  rw [mul_add,←add_assoc]
  have ad : D ≤ A*D := Nat.le_mul_of_pos_left D Ap
  have ar : A*r+A ≤ A*D := by
    calc
      _ = A*(r+1) := by rw [mul_add,Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left A small
  refine ⟨dvd_add divides (dvd_mul_left D A), by omega, ?_⟩
  rw [show 2*D*A=A*D+A*D by ring]
  omega

private theorem source_size {H k : ℕ}
    (upper : pulseValue k < 2*2^(5*H+100)*3^(H+5)) :
    (sourceValue k).size ≤ 7*H+113 := by
  have c := Nat.pow_le_pow_left (show 3 ≤ 2^2 by decide) (H+5)
  rw [←pow_mul] at c
  have scaled := Nat.mul_le_mul_left (2*2^(5*H+100)) c
  have source_lt : sourceValue k < 4*pulseValue k := by dsimp [sourceValue,pulseValue]; omega
  have eq : 4*(2*2^(5*H+100)*2^(2*(H+5)))=(2:ℕ)^(7*H+113) := by
    rw [show 7*H+113=(5*H+100)+(2*(H+5))+3 by omega,pow_add,pow_add]
    ring
  apply Nat.size_le.mpr
  omega

theorem bank_miss_on_address {H v : ℕ}
    (upper : pulseValue (3^H*v) < 2*2^(5*H+100)*3^(H+5))
    (miss : ∀ d ≤ 7*H+113, ¬ 3^(H+3) ∣ 2^d*59+1) :
    TriplingExactWordDecision.bank (parentValue (3^H*v))
      (6*parentValue (3^H*v)-1) = false := by
  let k := 3^H*v
  let B := parentValue k
  have z : 6*B-1=59+3^(H+3)*(32*v) := by
    have linear : 6*B=60+3^(H+3)*(32*v) := by
      dsimp [B,k,parentValue]
      rw [pow_add,show (3:ℕ)^3=27 by decide]
      ring
    rw [linear]
    omega
  have phase : 6*B-1 ≡ 59 [MOD 3^(H+3)] := by
    rw [z]
    change (59+3^(H+3)*(32*v))%(3^(H+3)) = 59%(3^(H+3))
    rw [Nat.add_mul_mod_self_left]
  have size := source_size upper
  have source_upper : sourceValue k < 2^(7*H+113) := Nat.size_le.mp size
  have parent_le : B+1 ≤ sourceValue k := by dsimp [B,parentValue,sourceValue]; omega
  have log_lt : (B+1).log2 < 7*H+113 :=
    (Nat.log2_lt (by omega : B+1 ≠ 0)).mpr (parent_le.trans_lt source_upper)
  exact upper_bank_miss (by dsimp [B,parentValue]; omega) phase log_lt.le miss

private theorem survives_longer {H k : ℕ} (large : 8 ≤ H)
    (power : 2^(5*H+100) ∣ pulseValue k)
    (upper : pulseValue k < 2*2^(5*H+100)*3^(H+5)) :
    ∀ i ≤ (sourceValue k).size, sourceValue k ≤ shortcutStep^[i] (sourceValue k) := by
  let A := H+H/4
  have base : 4*A+100 ≤ 5*H+100 := by dsimp [A]; omega
  have extra : 5*H+100 ≤ (4*A+100)+3 := by dsimp [A]; omega
  have more : H+2 ≤ A := by dsimp [A]; omega
  have powerA := (Nat.pow_dvd_pow 2 base).trans power
  have shift : (2:ℕ)^(5*H+100) ≤ 2^(4*A+100)*8 := by
    calc
      _ ≤ 2^((4*A+100)+3) := Nat.pow_le_pow_right (by decide) extra
      _ = _ := pow_add (2:ℕ) _ 3
  have ternary : 8*3^(H+5) ≤ (3:ℕ)^(A+5) := by
    have step := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show (H+5)+2 ≤ A+5 by omega)
    rw [pow_add] at step
    have grow := Nat.mul_le_mul_right (3^(H+5)) (by decide : 8 ≤ (3:ℕ)^2)
    rw [mul_comm ((3:ℕ)^2)] at grow
    exact grow.trans step
  have cap : 2*2^(5*H+100)*3^(H+5) ≤ 2*2^(4*A+100)*3^(A+5) := by
    calc
      _ ≤ 2*(2^(4*A+100)*8)*3^(H+5) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ shift)
      _ = 2*2^(4*A+100)*(8*3^(H+5)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ternary
  exact survives A k (pulseValue k) rfl powerA (upper.trans_le cap)

/-- At cofinally large exact caps H, every sufficiently large addressed
source chosen by the CRT construction is a literal sparse parent with no
upper bank. The obstruction quantifies both ordinary clocks independently. -/
theorem cofinal_upper_bank_miss (M : ℕ) :
    ∃ H ≥ M, ∃ B > M, TriplingMersenneSupport.S B ∧
      TriplingExactWordDecision.bank B (6*B-1)=false ∧
      (let v := shortcutStep^[3] (9*B-1)
       (∀ y i g : ℕ, i ≤ H → g ≤ H → 6*y ≤ B → shortcutStep^[i] v ≠ shortcutStep^[g] y) ∧
       (∀ c y i g : ℕ, 0 < c → c ≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
         i ≤ H → g ≤ H → shortcutStep^[i] v=shortcutStep^[g] y → c=B ∧ y=9*B-1 ∧ g=i+3)) := by
  obtain ⟨q,hq,no_phase⟩ := unbounded_no_phase 59 7 113 (max M 8+3)
  let H := q-3
  have phasePower : H+3=q := by dsimp [H]; omega
  have bigH : 8 ≤ H := by dsimp [H]; omega
  have targetH : M ≤ H := by dsimp [H]; omega
  have miss : ∀ d ≤ 7*H+113, ¬ 3^(H+3) ∣ 2^d*59+1 := by
    intro d small
    rw [phasePower]
    exact no_phase d (by omega)
  obtain ⟨v, div, low, upper⟩ := longer_address H (5*H+100)
  let k := 3^H*v
  let B := parentValue k
  have addr : pulseValue k=17+3^(H+5)*v := by
    dsimp only [pulseValue,k]
    rw [pow_add]
    have p : (3:ℕ)^5=243 := by decide
    rw [p]
    ring
  have lower : 2^(5*H+100) ≤ pulseValue k := by rw [addr]; exact low
  have div' : 2^(5*H+100) ∣ pulseValue k := by rw [addr]; exact div
  have upper' : pulseValue k < 2*2^(5*H+100)*3^(H+5) := by rw [addr]; exact upper
  have tge : 2^(H+10) ≤ pulseValue k :=
    (Nat.pow_le_pow_right (by decide) (by omega : H+10 ≤ 5*H+100)).trans lower
  have bigt : 2*2^H < pulseValue k := by
    rw [pow_add] at tge
    have pos : 0 < (2:ℕ)^H := by positivity
    omega
  have regt : 1024 ≤ pulseValue k :=
    (Nat.pow_le_pow_right (by decide) (by omega : 10 ≤ 5*H+100)).trans lower
  have largeB : M < B := by
    have twice : M+2 < (2:ℕ)^(H+2) :=
      (by omega : M+2 ≤ H+2).trans_lt (Nat.lt_two_pow_self)
    have enough := (Nat.pow_le_pow_right (by decide) (by omega : H+1 ≤ H+10)).trans tge
    have xtra : 2*(M+2) < pulseValue k := by
      have pp : (2:ℕ)^(H+3) ≤ (2:ℕ)^(H+10) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at pp
      have := pp.trans tge
      omega
    dsimp [pulseValue] at xtra
    change M < 10+144*k
    omega
  have survive := survives_longer bigH div' upper'
  have sparse : TriplingMersenneSupport.S B := by
    apply TriplingMersenneSupport.sparse_of_row_zero B
    · dsimp [B,parentValue]; omega
    · dsimp [B,parentValue,pulseValue] at regt ⊢
      omega
    · have eq : 4*B-1=sourceValue k := by dsimp [B,parentValue,sourceValue]; omega
      rw [eq]
      exact no_drop survive
  have power : 2^H ∣ pulseValue k :=
    (Nat.pow_dvd_pow 2 (by omega : H ≤ 5*H+100)).trans div'
  exact ⟨H,targetH,B,largeB,sparse,bank_miss_on_address upper' miss,
    RowZeroConditionedContact.address_first_contact power bigt regt addr⟩

#print axioms phase_miss_of_period
#print axioms unbounded_no_phase
#print axioms upper_bank_miss
#print axioms bank_miss_on_address
#print axioms cofinal_upper_bank_miss
end CollatzConjecture.RowZeroCofinalUpperBankMiss
