import Collatz.Ledger.PowerBoundaryFrequency
import Collatz.Ledger.PowerBoundaryMeans

/-!
# Transfer the summability of forward losses to all changes

A quarter of the old change count and twice the retained count
control each next scale. Truncate before absorbing the quarter.
-/
namespace CollatzConjecture.PowerBoundaryCollect
open Finset PowerBoundaryVariation PowerBoundaryMeans
open PowerBoundaryQuartet (total mark paid line changeAt)
open PowerPairTransfer (Inv)
open PowerBoundaryFrequency (Change K price)
open PowerBoundaryLinks (Loss)
open PowerBoundaryBlockTable (Exempt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 65000
set_option exponentiation.threshold 8192
variable {P : ℕ → Prop}

def tally (p : ℕ → Prop) := total (fun i => mark (p i))
def retained (P : ℕ → Prop) := total (paid Exempt P)
def losses (P : ℕ → Prop) := tally (Loss 729 P)

theorem as_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem as_card (p : ℕ → Prop) (n : ℕ) :
    tally p n = ((range n).filter p).card := by
  simp [tally,as_sum,mark]

theorem kept (P : ℕ → Prop) : retained P=tally (Change P) := by
  have e : paid Exempt P=(fun i => mark (Change P i)) := by
    funext i
    by_cases q : Exempt i
    · simp [paid,Change,mark,q]
    simp only [paid,q,ite_false,changeAt,PowerBoundaryQuartet.edge,line,
      show 1+3*(i+1)=4+3*i by omega,show 1+3*(i+1+1)=7+3*i by omega,
      Change,not_false_eq_true,true_and]
  rw [retained,e]
  rfl

theorem preimages (inv : Inv P) (n : ℕ) :
    retained P n ≤ losses P (2^137*n)*K := by
  rw [kept,losses,as_card,as_card]
  apply PowerBoundaryFrequency.count inv
  · intro i h
    exact (mem_filter.mp h).2
  intro i h d _ b r
  have hi:=mem_range.mp (mem_filter.mp h).1
  refine mem_filter.mpr ⟨mem_range.mpr (b.trans_le ?_),r⟩
  calc
    price i ≤ 2^135*(4*n) := Nat.mul_le_mul_left _ (show 4+3*i ≤ 4*n by omega)
    _ = 2^137*n := by rw [←Nat.mul_assoc];rfl

theorem small_retained (inv : Inv P) (s : Small (losses P)) : Small (retained P) := by
  have h : Monotone (losses P) := mono _
  apply Summable.of_nonneg_of_le (mass_nonneg _) _ ((scaled_sum h s (2^137)).mul_right (K:ℝ))
  intro j
  change mass (retained P) j ≤ scaled (losses P) (2^137) j * K
  unfold mass scaled
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast preimages inv (4^j)) (by positivity)

theorem offset (f : ℕ → ℕ) (n : ℕ) :
    total f (n+1)=f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total f (n+1) + f (n+1)=f 0+(total (fun i => f (i+1)) n+ f (n+1))
    rw [ih,Nat.add_assoc]

theorem fourfold (inv : Inv P) (n : ℕ) :
    D P (4*n) ≤ D P n + 2*retained P (4*n) := by
  have z : changeAt P 0=0 := (PowerBoundaryQuartet.equal _ _).mpr
    (PowerBoundaryQuartet.four inv 0).symm
  apply (show D P (4*n) ≤ total (changeAt P) (4*n+1) from mono _ (by omega)).trans
  rw [offset,z,Nat.zero_add]
  exact PowerBoundaryQuartet.count inv PowerBoundaryBlockTable.isolated n

theorem recurrence (inv : Inv P) (j : ℕ) :
    mass (D P) (j+1) ≤ mass (D P) j/4+2*mass (retained P) (j+1) := by
  have e : (D P (4*4^j):ℝ) ≤ D P (4^j) + 2*(retained P (4*4^j):ℝ) := by
    exact_mod_cast fourfold inv (4^j)
  unfold mass
  rw [pow_succ',pow_succ']
  field_simp
  linarith

theorem absorb {f p : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (hp : ∀ j, 0 ≤ p j)
    (sp : Summable p) (step : ∀ j, f (j+1) ≤ f j/4 + 2*p (j+1)) :
    Summable f := by
  let t:=∑' j, p (j+1)
  have w:= (summable_nat_add_iff 1).mpr sp
  have tt : 0 ≤ t := tsum_nonneg (fun j => hp _)
  apply summable_of_sum_range_le hf (c:=2*f 0+4*t)
  intro n
  induction n with
  | zero => simp only [range_zero,sum_empty];linarith [hf 0]
  | succ n ih =>
    have v : ∑ j ∈ range n, p (j+1) ≤ t := w.sum_le_tsum _ (fun i _ => hp _)
    have e:=sum_le_sum (s:=range n) (fun j _ => step j)
    rw [sum_add_distrib,←Finset.sum_div,←mul_sum] at e
    rw [sum_range_succ']
    linarith [hf 0]

theorem changes (inv : Inv P) (s : Small (losses P)) : Small (D P) :=
  absorb (mass_nonneg _) (mass_nonneg _) (small_retained inv s) (recurrence inv)

#print axioms as_sum
#print axioms as_card
#print axioms kept
#print axioms preimages
#print axioms small_retained
#print axioms offset
#print axioms fourfold
#print axioms recurrence
#print axioms absorb
#print axioms changes
end
end CollatzConjecture.PowerBoundaryCollect
