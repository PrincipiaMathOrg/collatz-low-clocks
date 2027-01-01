import Collatz.Community.Ledger.PurePeriodicPumpPurchases
import Collatz.Ledger.ShortcutBlockTransport

namespace CollatzConjecture.PureRawInverseComposition
open Function TriplingNineStackedThree
open private cancels from Collatz.Community.Ledger.PurePeriodicPumpPurchases

set_option maxHeartbeats 9000000
set_option maxRecDepth 16000

/-- Both contacts have the same raw donor clock and meet the original pair. -/
def Paired (n x y : ℕ) : Prop :=
  (shortcutStep^[n] x = y ∧ shortcutStep^[n] (9*x-1) = 9*y-1) ∨
  (shortcutStep^[n] x = 9*y-1 ∧ shortcutStep^[n] (9*x-1) = y)

theorem paired_comp {m n x y z : ℕ} (first : Paired m x y) (last : Paired n y z) :
    Paired (n+m) x z := by
  unfold Paired at *
  rcases first with ⟨xl,xh⟩ | ⟨xl,xh⟩ <;>
    rcases last with ⟨yl,yh⟩ | ⟨yl,yh⟩ <;>
    simp [iterate_add_apply,xl,xh,yl,yh]

structure Block where
  clock : ℕ
  weightPower : ℕ
  residue : ℕ
  intercept : ℕ
  crossed : Bool

abbrev Block.modulus (b : Block) : ℕ := 2^b.clock
abbrev Block.weight (b : Block) : ℕ := 3^b.weightPower
def Block.base (b : Block) : ℕ := (b.weight*b.residue+b.intercept)/b.modulus

/-- The finite checks only evaluate the two words at their reference inputs. -/
structure Valid (b : Block) : Prop where
  residueBound : b.residue < b.modulus
  residuePos : 0 < b.residue
  basePos : 0 < b.base
  exact : b.modulus*b.base = b.weight*b.residue+b.intercept
  lower : shortcutStep^[b.clock] b.residue =
    if b.crossed then 9*b.base-1 else b.base
  upper : shortcutStep^[b.clock] (9*b.residue-1) =
    if b.crossed then b.base else 9*b.base-1
  lowerWeight : shortcutSlope b.clock b.residue =
    if b.crossed then 9*b.weight else b.weight
  upperWeight : 9*shortcutSlope b.clock (9*b.residue-1) =
    if b.crossed then b.weight else 9*b.weight

theorem blockContact {b : Block} (h : Valid b) {x z : ℕ}
    (eq : b.modulus*z=b.weight*x+b.intercept) : Paired b.clock x z := by
  have hmod : Nat.ModEq b.modulus (b.weight*x+b.intercept)
      (b.weight*b.residue+b.intercept) := by
    change (b.weight*x+b.intercept)%b.modulus = (b.weight*b.residue+b.intercept)%b.modulus
    rw [←eq,←h.exact]
    simp
  have cop : Nat.Coprime b.modulus b.weight :=
    ((by decide : Nat.Coprime 2 3).pow_left b.clock).pow_right b.weightPower
  have same := cancels cop (Nat.ModEq.add_right_cancel' b.intercept hmod)
  change x%b.modulus=b.residue%b.modulus at same
  rw [Nat.mod_eq_of_lt h.residueBound] at same
  let u := x/b.modulus
  have expand : b.residue+b.modulus*u=x := by
    have hx := Nat.mod_add_div x b.modulus
    rw [same] at hx
    exact hx
  have image : z=b.base+b.weight*u := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b.clock)
    rw [eq,←expand]
    calc
      _ = (b.weight*b.residue+b.intercept)+b.modulus*(b.weight*u) := by ring
      _ = _ := by rw [←h.exact,Nat.mul_add]
  have upperExpand : 9*x-1=(9*b.residue-1)+b.modulus*(9*u) := by
    rw [←expand,show 9*(b.residue+b.modulus*u)=9*b.residue+b.modulus*(9*u) by ring]
    have := h.residuePos
    omega
  have lo := shortcutIterate_add_pow b.clock b.residue u
  have hi := shortcutIterate_add_pow b.clock (9*b.residue-1) (9*u)
  rw [expand,h.lower,h.lowerWeight] at lo
  rw [←upperExpand,h.upper,
    show shortcutSlope b.clock (9*b.residue-1)*(9*u)=
      (9*shortcutSlope b.clock (9*b.residue-1))*u by ring,h.upperWeight] at hi
  have upperImage : 9*z-1=(9*b.base-1)+(9*b.weight)*u := by
    rw [image,show 9*(b.base+b.weight*u)=9*b.base+(9*b.weight)*u by ring]
    have := h.basePos
    omega
  cases hc : b.crossed with
  | false =>
    left
    constructor
    · simpa only [hc,Bool.false_eq_true,if_false,image] using lo
    · simpa only [hc,Bool.false_eq_true,if_false,upperImage] using hi
  | true =>
    right
    constructor
    · simpa only [hc,if_true,upperImage] using lo
    · simpa only [hc,if_true,image] using hi

def totalClock : List Block → ℕ
  | [] => 0
  | b :: bs => totalClock bs+b.clock

def weightPower : List Block → ℕ
  | [] => 0
  | b :: bs => weightPower bs+b.weightPower

abbrev scale (bs : List Block) : ℕ := 3^weightPower bs

def deficit : List Block → ℕ
  | [] => 12
  | b :: bs => b.modulus*deficit bs+b.intercept*scale bs

/-- The list is in execution order from the final donor back to the parent. -/
theorem wordContact (bs : List Block) (cert : ∀ b ∈ bs, Valid b)
    (t x : ℕ) (eq : scale bs*x+deficit bs=2^(812+66*t+totalClock bs)) :
    Paired (totalClock bs) x (2^(812+66*t)-12) := by
  induction bs generalizing x with
  | nil =>
    simp only [scale,weightPower,deficit,totalClock,pow_zero,one_mul,add_zero] at eq
    have hx : x=2^(812+66*t)-12 := by omega
    exact Or.inl ⟨by simpa only [totalClock,iterate_zero_apply] using hx,
      by simp only [totalClock,iterate_zero_apply,hx]⟩
  | cons b bs ih =>
    have tail : ∀ c ∈ bs, Valid c := fun c hc => cert c (List.mem_cons_of_mem _ hc)
    have here := cert b (by simp)
    have s : scale (b::bs)=scale bs*b.weight := by
      unfold scale
      rw [weightPower,pow_add]
    have prep : scale bs*(b.weight*x+b.intercept)+b.modulus*deficit bs =
        b.modulus*2^(812+66*t+totalClock bs) := by
      calc
        _ = scale (b::bs)*x+deficit (b::bs) := by rw [s, deficit]; ring
        _ = _ := by rw [eq,totalClock,←Nat.add_assoc,pow_add,mul_comm]
    have d : b.modulus ∣ scale bs*(b.weight*x+b.intercept) := by
      have sum : b.modulus ∣ scale bs*(b.weight*x+b.intercept)+b.modulus*deficit bs := by
        rw [prep]
        exact dvd_mul_right _ _
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub sum (dvd_mul_right b.modulus (deficit bs))
    have cop : Nat.Coprime b.modulus (scale bs) :=
      ((by decide : Nat.Coprime 2 3).pow_left b.clock).pow_right (weightPower bs)
    obtain ⟨z,hz⟩ := cop.dvd_of_dvd_mul_left d
    have contact := blockContact here hz.symm
    have tailEq : scale bs*z+deficit bs=2^(812+66*t+totalClock bs) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b.clock)
      calc
        _ = scale bs*(b.weight*x+b.intercept)+b.modulus*deficit bs := by rw [hz]; ring
        _ = _ := prep
    exact paired_comp contact (ih tail z tailEq)

private theorem labelIterate {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (n x : ℕ) : P x ↔ P ((shortcutStep^[n]) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply]
    exact (inv x).trans (ih (shortcutStep x))

theorem transport {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {n C B : ℕ} (contacts : Paired n C B) (paid : P C ↔ P (9*C-1)) :
    P B ↔ P (9*B-1) := by
  have lo := labelIterate inv n C
  have hi := labelIterate inv n (9*C-1)
  rcases contacts with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a] at lo
    rw [b] at hi
    exact lo.symm.trans (paid.trans hi)
  · rw [a] at lo
    rw [b] at hi
    exact hi.symm.trans (paid.symm.trans lo)

#print axioms paired_comp
#print axioms blockContact
#print axioms wordContact
#print axioms transport
end CollatzConjecture.PureRawInverseComposition
