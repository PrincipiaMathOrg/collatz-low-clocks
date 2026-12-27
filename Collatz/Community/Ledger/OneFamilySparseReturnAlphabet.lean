import Collatz.Community.Ledger.OneFamilySparseDonorLift

namespace CollatzConjecture.OneFamilySparseReturnAlphabet
open private transfer from Collatz.Community.Ledger.OneFamilySparseDonorLift
open OneFamilySparseDonorLift (contact)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

def headers : List (ℕ × ℕ) :=
  [(3753,4283), (28041,31985), (43247,49319), (50847,57986), (55535,63332),
   (252425,287864), (326313,372113), (342569,390653), (369279,421109), (378095,431162),
   (381567,435122), (386537,440792), (465311,530621), (546975,623744), (709513,809099),
   (908329,1035818), (941055,1073132), (948393,1081502), (1000175,1140551), (1175545,1340540),
   (1230313,1402991), (1339833,1527893), (1362857,1554137), (1414639,1613186), (1444521,1647260),
   (1486239,1694834), (1496303,1706309), (1541001,1757285), (1577513,1798919), (1779177,2028887),
   (1780735,2030660), (2166431,2470490), (2230431,2543471), (2309535,2633678), (2323689,2649824),
   (2383785,2718350), (2413097,2751776), (2435567,2777399), (2650271,3022235), (2658463,3031577),
   (2866591,3268916), (3063977,3494006), (3100409,3535559), (3115759,3553055), (3127977,3566987),
   (3179759,3626036), (3207081,3657194), (3258863,3716243), (3288223,3749723), (3300511,3763736),
   (3547817,4045751), (3556009,4055093), (3572201,4073561), (3599599,4104800), (3607791,4114142),
   (3623071,4131566), (3764137,4292432), (3815919,4351481), (4122617,4701230), (4185769,4773239)]

def good (r : ℕ × ℕ) : Bool :=
  0 < r.1 && r.1 < r.2 && r.2 < 4782969 &&
  contact r.1 4194304 22 r.2 4782969 0 &&
  contact (9*r.1-1) (9*4194304) 22 (9*r.2-1) (9*4782969) 0

theorem alphabet : headers.length = 60 ∧ (headers.map Prod.snd).Nodup ∧
    headers.all good = true := by decide +kernel

inductive Linked : ℕ → ℕ → ℕ → Prop
  | start (x : ℕ) : Linked 0 x x
  | snoc {k x : ℕ} (r : ℕ × ℕ) (mem : r ∈ headers) (n : ℕ)
      (prior : Linked k x (r.1+4194304*n)) : Linked (k+1) x (r.2+4782969*n)

private theorem upper {a : ℕ} (p : 0 < a) (s n : ℕ) :
    9*(a+s*n)-1 = (9*a-1)+(9*s)*n := by
  rw [Nat.mul_add, ←Nat.mul_assoc]; omega

theorem transport {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (chain : Linked k x y) : x ≤ y ∧ (P x ↔ P y) ∧
    (P (9*x-1) ↔ P (9*y-1)) := by
  induction chain with
  | start => exact ⟨le_rfl,Iff.rfl,Iff.rfl⟩
  | snoc r mem n prior ih =>
    have ok := List.all_eq_true.mp alphabet.2.2 r mem
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hi := transfer inv ok.2 n
    rw [←upper ok.1.1.1.1, ←upper (Nat.zero_lt_of_lt ok.1.1.1.2)] at hi
    exact ⟨by omega, ih.2.1.trans (transfer inv ok.1.2 n), ih.2.2.trans hi⟩

def seed (n : ℕ) := 5001829608102353063841358835287658026903423 + 3^91*n
def donor (n : ℕ) := 285658213398064044734558528219119762 +
  1495381495258030357016782942815387648*n

theorem original_step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (n k t : ℕ) (chain : Linked k (seed n) (1459+4096*t))
    (below : TriplingAgreementBelowWith V P (154+432*t)) : Q P (154+432*t) := by
  have path := transport inv chain
  have price : 1769481*donor n < 154+432*t := by
    have budget : 256*1769481*donor n < 27*seed n := by unfold donor seed; omega
    omega
  have ranked : V (donor n) < V (154+432*t) := by
    unfold OneFamilyChainEndToEnd.V TriplingOneFamilySparseRequests.rank
    split <;> split <;> omega
  have paid := below (donor n) (by unfold donor; omega) (by unfold donor; omega) ranked
  have lo := transfer inv (x:=285658213398064044734558528219119762)
    (s:=1495381495258030357016782942815387648) (h:=117)
    (y:=5001829608102353063841358835287658026903423) (d:=3^91) (k:=0)
    (by decide +kernel) n
  have hi := transfer inv (x:=9*285658213398064044734558528219119762-1)
    (s:=9*1495381495258030357016782942815387648) (h:=117)
    (y:=9*5001829608102353063841358835287658026903423-1) (d:=9*3^91) (k:=0)
    (by decide +kernel) n
  rw [←upper (by decide), ←upper (by decide)] at hi
  have tail1 := transfer inv (x:=1459) (s:=4096) (h:=8)
    (y:=154) (d:=432) (k:=0) (by decide +kernel) t
  have tail2 := transfer inv (x:=9*1459-1) (s:=9*4096) (h:=11)
    (y:=9*154-1) (d:=9*432) (k:=3) (by decide +kernel) t
  rw [←upper (by decide), ←upper (by decide)] at tail2
  exact tail1.symm.trans (path.2.1.symm.trans (lo.symm.trans
    (paid.trans (hi.trans (path.2.2.trans tail2)))))

#print axioms alphabet
#print axioms transport
#print axioms original_step
end CollatzConjecture.OneFamilySparseReturnAlphabet
