import Collatz.Community.Ledger.OriginalEarlyPairRigidity

/-! # A reduction before the first meeting preserves the whole remaining clock

For sufficiently small observed clocks the lower and upper contacts
have the same clock difference, including when the tips are exchanged.
After aligning the two pairs, every subsequent comparison is identical.
-/
namespace CollatzConjecture.OriginalEarlyPairClockTransfer

open Function OriginalEarlyPairRigidity
local notation "T" => shortcutStep
set_option Elab.async false

def exponent (s : Bool) := if s then 2 else 0
def odds (n i : ℕ) (s : Bool) := shortcutOddCount i (arm s n)+exponent s

private theorem factor (m i n : ℕ) (s : Bool) : coeff m i s n=2^(m-i)*3^(odds n i s) := by
  have multS : mult s=3^(exponent s) := by cases s <;> decide
  unfold coeff odds;rw [multS,shortcutSlope_eq_three_pow,pow_add];ring

private theorem unique_powers {p q a b : ℕ} (eqn : 2^p*3^a=2^q*3^b) : p=q ∧ a=b := by
  have read (i j : ℕ) : (2^i*3^j).factorization 2=i := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow,Nat.factorization_pow]
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    norm_num
  have twice:=congrArg (fun n : ℕ=>n.factorization 2) eqn
  change (2^p*3^a).factorization 2=(2^q*3^b).factorization 2 at twice
  rw [read,read] at twice
  subst q
  have threes:=Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^p) eqn
  exact ⟨rfl,(Nat.pow_right_injective (by decide : 1 < 3)) threes⟩

/-- Odds include the original multiplier nine on each upper tip. -/
theorem clocks {B C m i j k l : ℕ} {s : Bool} (bp : 0 < B) (cp : 0 < C)
    (ie : i ≤ m) (je : j ≤ m) (ke : k ≤ m) (le : l ≤ m)
    (big : 20*(3^m*3^m) ≤ B) (hit : Contacts B C i j k l s) :
    i+l=j+k ∧ odds B i false+odds C l (!s)=odds B k true+odds C j s := by
  have h:=leading bp cp ie je ke le big hit
  simp only [factor] at h
  have ordered (a b c d : ℕ) :
      2^a*3^b*(2^c*3^d)=2^(a+c)*3^(b+d) := by rw [pow_add,pow_add];ring
  rw [ordered,ordered] at h
  obtain ⟨two,three⟩:=unique_powers h
  exact ⟨by omega,three⟩

def Sync (n t : ℕ) := T^[t] (arm false n)=T^[t] (arm true n)
def First (n t : ℕ) := Sync n t ∧ ∀ u < t, ¬Sync n u

private theorem carry {i j I J x y : ℕ} (hi : i ≤ I) (hj : j ≤ J)
    (gap : I-i=J-j) (eqn : T^[i] x=T^[j] y) : T^[I] x=T^[J] y := by
  calc
    _ = T^[I-i] (T^[i] x) := by rw [←iterate_add_apply,Nat.sub_add_cancel hi]
    _ = T^[J-j] (T^[j] y) := by rw [gap,eqn]
    _ = _ := by rw [←iterate_add_apply,Nat.sub_add_cancel hj]

/-- This statement uses only the two observed contacts and their lag.
The rigidity theorem supplies the lag without knowing the child in advance. -/
theorem aligned {B C i j k l : ℕ} {s : Bool} (lag : i+l=j+k) (hit : Contacts B C i j k l s)
    (p q : ℕ) :
    (T^[max i k+p] (arm false B)=T^[max i k+q] (arm true B)) ↔
    (T^[max j l+p] (arm s C)=T^[max j l+q] (arm (!s) C)) := by
  have lo:=carry (le_max_left i k) (le_max_left j l) (by omega) hit.low
  have hi:=carry (le_max_right i k) (le_max_right j l) (by omega) hit.high
  rw [Nat.add_comm (max i k) p,Nat.add_comm (max i k) q,Nat.add_comm (max j l) p,Nat.add_comm (max j l) q,
    iterate_add_apply T p (max i k),iterate_add_apply T q (max i k),iterate_add_apply T p (max j l),
    iterate_add_apply T q (max j l),lo,hi]

private theorem shifted {n I : ℕ} (apart : ¬Sync n I) (t : ℕ) :
    First n (I+t) ↔ Sync n (I+t) ∧ ∀ u < t, ¬Sync n (I+u) := by
  constructor
  · exact fun h=>⟨h.1,fun u hu=>h.2 _ (by omega)⟩
  · rintro ⟨hit,short⟩
    refine ⟨hit,?_⟩
    intro j hj touch
    by_cases before : j ≤ I
    · exact apart (carry before before rfl touch)
    · obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (show I ≤ j by omega)
      exact short u (by omega) touch

/-- While the tips are still separate at the aligned entries, the
number of further steps to first contact agrees exactly. -/
theorem first {B C m i j k l : ℕ} {s : Bool} (bp : 0 < B) (cp : 0 < C)
    (ie : i ≤ m) (je : j ≤ m) (ke : k ≤ m) (le : l ≤ m)
    (big : 20*(3^m*3^m) ≤ B) (hit : Contacts B C i j k l s)
    (apart : ¬Sync B (max i k)) :
    ∀ t, First B (max i k+t) ↔ First C (max j l+t) := by
  have lag:=(clocks bp cp ie je ke le big hit).1
  have same (t : ℕ) : Sync B (max i k+t) ↔ Sync C (max j l+t) := by
    have a:=aligned lag hit t t
    cases s with
    | false => exact a
    | true => exact a.trans eq_comm
  have separate : ¬Sync C (max j l) := by simpa only [Nat.add_zero] using (same 0).not.mp apart
  intro t
  rw [shifted apart,shifted separate]
  exact and_congr (same t) (forall_congr' fun u=>imp_congr_right fun _=>(same u).not)

#print axioms clocks
#print axioms aligned
#print axioms first
end CollatzConjecture.OriginalEarlyPairClockTransfer
