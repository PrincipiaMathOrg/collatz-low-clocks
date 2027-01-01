import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314Raw53OrdinaryBuyerCharts
open Function
open Row314DirectAffineCoupons (Form val cut upper agree meet_of_agree)
open Row314RegisteredCarryCharts (buyer)
open Row314SmallerTransfers (Meets)

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def raw : Form := (3030740778559762,10968475320188928)

theorem raw_eq (s : ℕ) : val raw s = buyer s := by
  change 3030740778559762 + 10968475320188928*s =
    82+576*(14923+16384*(321148848+1162261467*s))
  omega

private theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ t n : ℕ, P n ↔ P (shortcutStep^[t] n)
  | 0, _ => Iff.rfl
  | t+1, n => by
    rw [Function.iterate_succ_apply]
    exact (inv n).trans (labels inv t _)

private theorem same_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (h : Meets x y) : P x ↔ P y := by
  obtain ⟨i,j,eq⟩ := h
  have left := labels inv i x
  rw [eq] at left
  exact left.trans (labels inv j y).symm

def certified (r m h : ℕ) : Bool :=
  agree h h (cut raw r m) (upper (cut raw r m))

/-- Equality of the two affine heads proves the buyer label on every natural lift. -/
theorem original {r m h : ℕ} (ok : certified r m h = true) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ThreeLowPairRank.Q P (buyer (r + m*k)) := by
  let s := cut raw r m
  have left : val s k = buyer (r+m*k) :=
    (Row314DirectAffineCoupons.val_cut raw r m k).trans (raw_eq _)
  have pos : 0 < s.1 := by simp [s,cut,val,raw]
  have right : val (upper s) k = 9*val s k - 1 := by
    simp only [val,upper,Nat.mul_add,Nat.mul_assoc]
    omega
  have hit : Meets (val s k) (val (upper s) k) := meet_of_agree ok k
  rw [right,left] at hit
  exact same_label inv hit

def shallow : List (ℕ × ℕ × ℕ) :=
  [(1009,1024,30),(391,2048,31),(763,2048,31),(1321,2048,31),
   (881,4096,32),(2190,4096,32),(2457,4096,32),(2749,4096,32),
   (2951,4096,32),(3018,4096,32),(3203,4096,32),(3323,4096,32)]

theorem shallow_checked :
    shallow.all (fun w => certified w.1 w.2.1 w.2.2) = true := by decide +kernel

theorem selected_original {r m h : ℕ} (present : (r,m,h) ∈ shallow) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ThreeLowPairRank.Q P (buyer (r+m*k)) :=
  original (List.all_eq_true.mp shallow_checked _ present) k inv

#print axioms original
#print axioms shallow_checked
#print axioms selected_original

end CollatzConjecture.Row314Raw53OrdinaryBuyerCharts
