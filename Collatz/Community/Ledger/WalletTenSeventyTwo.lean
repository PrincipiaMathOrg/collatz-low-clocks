import Collatz.Community.Ledger.WalletPairedAll
namespace CollatzConjecture.WalletTenSeventyTwo
open WalletPairedWords (Arm val)
set_option maxHeartbeats 550000
inductive Class | zero | one | two | three deriving DecidableEq
def start : Class→ℕ
  | .zero=>22725989685271351
  | .one=>9846676623465271
  | .two=>57354566162455351
  | .three=>15845983579282231
def stride : Class→ℕ
  | .zero=>69331597085638656
  | .one=>623984373770747904
  | .two=>69331597085638656
  | .three=>23110532361879552
def lowerBase : Class→ℕ
  | .zero=>67488417128084
  | .one=>29241262030514
  | .two=>170323446370334
  | .three=>47057151939854
def upperBase : Class→ℕ
  | .zero=>147597168259119703
  | .one=>63950640060734113
  | .two=>372497377211920453
  | .three=>102913991292460693
def exponent : Class→ℕ
  | .zero=>30
  | .one=>32
  | .two=>30
  | .three=>29
def index (e : Class) (t : ℕ) := start e+stride e*t
def buyer (e : Class) (t : ℕ) := 82+288*index e t
def lo (e : Class) : Arm:=⟨lowerBase e,3^exponent e,(show Odd (3:ℕ) by decide).pow⟩
def hi (e : Class) : Arm:=⟨upperBase e,3^(exponent e+7),(show Odd (3:ℕ) by decide).pow⟩
theorem compatible (e : Class) : WalletPairedAll.Compatible (lo e) (hi e) :=by
  refine ⟨7,0,?_⟩;dsimp [lo,hi];rw [pow_add];ring
private theorem line (B R v y j : ℕ) (h : shortcutStep^[34] B=y) (s : shortcutSlope 34 B=3^j) :
    shortcutStep^[34] (B+2^34*R*v)=y+(3^j*R)*v := by
  rw [Nat.mul_assoc,shortcutIterate_add_pow,h,s];ring
theorem chart (e : Class) (t : ℕ) :
    shortcutStep^[34] (buyer e t)=val (lo e) t ∧ shortcutStep^[34] (9*buyer e t-1)=val (hi e) t :=by
  cases e
  · have l:=line 6545085029358149170 1162261467 t 67488417128084 11 (by decide +kernel) (by decide +kernel)
    have u:=line 58905765264223342529 10460353203 t 147597168259119703 16 (by decide +kernel) (by decide +kernel)
    have leq : buyer .zero t=6545085029358149170+2^34*1162261467*t :=by dsimp only [buyer,index,start,stride];omega
    have heq : 9*buyer .zero t-1=58905765264223342529+2^34*10460353203*t :=by dsimp only [buyer,index,start,stride];omega
    constructor
    · rw [leq,l];rfl
    · rw [heq,u];rfl
  · have l:=line 2835842867557998130 10460353203 t 29241262030514 11 (by decide +kernel) (by decide +kernel)
    have u:=line 25522585808021983169 94143178827 t 63950640060734113 16 (by decide +kernel) (by decide +kernel)
    have leq : buyer .one t=2835842867557998130+2^34*10460353203*t :=by dsimp only [buyer,index,start,stride];omega
    have heq : 9*buyer .one t-1=25522585808021983169+2^34*94143178827*t :=by dsimp only [buyer,index,start,stride];omega
    constructor
    · rw [leq,l];rfl
    · rw [heq,u];rfl
  · have l:=line 16518115054787141170 1162261467 t 170323446370334 11 (by decide +kernel) (by decide +kernel)
    have u:=line 148663035493084270529 10460353203 t 372497377211920453 16 (by decide +kernel) (by decide +kernel)
    have leq : buyer .two t=16518115054787141170+2^34*1162261467*t :=by dsimp only [buyer,index,start,stride];omega
    have heq : 9*buyer .two t-1=148663035493084270529+2^34*10460353203*t :=by dsimp only [buyer,index,start,stride];omega
    constructor
    · rw [leq,l];rfl
    · rw [heq,u];rfl
  · have l:=line 4563643270833282610 387420489 t 47057151939854 11 (by decide +kernel) (by decide +kernel)
    have u:=line 41072789437499543489 3486784401 t 102913991292460693 16 (by decide +kernel) (by decide +kernel)
    have leq : buyer .three t=4563643270833282610+2^34*387420489*t :=by dsimp only [buyer,index,start,stride];omega
    have heq : 9*buyer .three t-1=41072789437499543489+2^34*3486784401*t :=by dsimp only [buyer,index,start,stride];omega
    constructor
    · rw [leq,l];rfl
    · rw [heq,u];rfl
#print axioms chart
end CollatzConjecture.WalletTenSeventyTwo
