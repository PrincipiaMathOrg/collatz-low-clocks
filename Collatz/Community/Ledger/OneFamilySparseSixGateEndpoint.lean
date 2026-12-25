import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.TriplingFullHorizonResidual
namespace CollatzConjecture.OneFamilySparseSixGateEndpoint
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests TriplingMersenneSupport
open private coeff affine label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
set_option maxHeartbeats 2000000
private theorem lift_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (a d h x s v : ℕ) (prec : 2^h ∣ d) (ok : coeff a d h=(x,s)) : P (a+d*v) ↔ P (x+s*v) := by
  have z := affine a d h v prec
  rw [ok] at z
  exact (label inv h _).trans (Iff.of_eq (congrArg P z))
theorem paid11716 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (21578189132614004611786+85002596691653613846528*v) := by
  have L := lift_label inv 21578189132614004611786 85002596691653613846528 73 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 194203702193526041506073 765023370224882524618752 73 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid11717 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (6827473905241149896698+26895352859468526256128*v) := by
  have L := lift_label inv 6827473905241149896698 26895352859468526256128 65 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 61447265147170349070281 242058175735216736305152 65 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid11718 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (9103298540321533195594+35860470479291368341504*v) := by
  have L := lift_label inv 9103298540321533195594 35860470479291368341504 67 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 81929686862893798760345 322744234313622315073536 67 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid11719 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (34564086645283321352074+136157723851059414171648*v) := by
  have L := lift_label inv 34564086645283321352074 136157723851059414171648 61 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 311076779807549892168665 1225419514659534727544832 61 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid11720 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (11521362215094440450698+45385907950353138057216*v) := by
  have L := lift_label inv 11521362215094440450698 45385907950353138057216 61 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 103692259935849964056281 408473171553178242514944 61 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid11721 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (3840454071698146816906+15128635983451046019072*v) := by
  have L := lift_label inv 3840454071698146816906 15128635983451046019072 61 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 34564086645283321352153 136157723851059414171648 61 3086263418966094026 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem unchanged_11716 (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (21578189132614004611786+85002596691653613846528*v) ∧
    Q P (6827473905241149896698+26895352859468526256128*v) ∧
    Q P (9103298540321533195594+35860470479291368341504*v) ∧
    Q P (34564086645283321352074+136157723851059414171648*v) ∧
    Q P (11521362215094440450698+45385907950353138057216*v) ∧
    Q P (3840454071698146816906+15128635983451046019072*v) := by
  exact ⟨paid11716 inv v, paid11717 inv v, paid11718 inv v, paid11719 inv v, paid11720 inv v, paid11721 inv v⟩
theorem paid12012 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (2460192202+1992248359960631574528*v) := by
  have L := lift_label inv 2460192202 1992248359960631574528 66 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 22141729817 17930235239645684170752 66 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid12013 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (7380576586+5976745079881894723584*v) := by
  have L := lift_label inv 7380576586 5976745079881894723584 66 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 66425189273 53790705718937052512256 66 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid12014 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (4920384394+3984496719921263149056*v) := by
  have L := lift_label inv 4920384394 3984496719921263149056 67 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 44283459545 35860470479291368341504 67 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid12015 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (5535432586+4482558809911421042688*v) := by
  have L := lift_label inv 5535432586 4482558809911421042688 64 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 49818893273 40343029289202789384192 64 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem paid12016 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (615048058+498062089990157893632*v) := by
  have L := lift_label inv 615048058 498062089990157893632 64 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  have U := lift_label inv 5535432521 4482558809911421042688 64 15013289 12157665459056928801 v (by decide +kernel) (by decide +kernel)
  unfold Q
  apply L.trans
  apply U.symm.trans
  apply Iff.of_eq
  congr 1
  omega
theorem unchanged_12012 (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) :
    Q P (2460192202+1992248359960631574528*v) ∧
    Q P (7380576586+5976745079881894723584*v) ∧
    Q P (4920384394+3984496719921263149056*v) ∧
    Q P (5535432586+4482558809911421042688*v) ∧
    Q P (615048058+498062089990157893632*v) := by
  exact ⟨paid12012 inv v, paid12013 inv v, paid12014 inv v, paid12015 inv v, paid12016 inv v⟩
#print axioms unchanged_11716
#print axioms unchanged_12012
end CollatzConjecture.OneFamilySparseSixGateEndpoint
