import Collatz.Community.Ledger.WalletUnifiedResidual
import Collatz.Community.Ledger.AffineHelperChain

/-! # Cheaper paths with a variable final clock

An ordinary path pays all but one of the high binary cells. At the exceptional
cell both alternatives of a three-term merge are accessible. This avoids any
bound on the valuation in the final merge. Everything before the specialization
to V works at any rank that assigns face value to all three bottom profiles.
-/
namespace CollatzConjecture.WalletBottomFork
open TriplingNineStackedThree (Bottom)
open WalletFiveEqualRank (Q)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open AffineHelperChain (Chain Hop)
open private endpoints_labels mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

variable {W : ℕ → ℕ} {P : ℕ → Prop}

def Face (W : ℕ → ℕ) := ∀ c, Bottom c → W c = c

theorem face (J : ℕ → ℕ) : Face (WalletUnifiedResidual.V J) :=
  fun _ bot => WalletSelectiveQuote.bottom_price (WalletUnifiedResidual.program J) bot

def OnFloor (f : Form) : Prop :=
  (f.constant % 288 = 244 ∧ f.slope % 288 = 0) ∨
  (f.constant % 144 = 91 ∧ f.slope % 144 = 0) ∨
  (f.constant % 288 = 82 ∧ f.slope % 288 = 0)

instance (f : Form) : Decidable (OnFloor f) := by unfold OnFloor; infer_instance

theorem on_floor {f : Form} (h : OnFloor f) (z : ℕ) : Bottom (value f z) := by
  rcases h with ⟨r,d⟩ | ⟨r,d⟩ | ⟨r,d⟩
  · exact Or.inl (mod_val f z 288 244 r d)
  · exact Or.inr (Or.inl (mod_val f z 144 91 r d))
  · exact Or.inr (Or.inr (mod_val f z 288 82 r d))

def Paid (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) :=
  TriplingAgreementBelowWith W P b → Q P b

def Line (W : ℕ → ℕ) (P : ℕ → Prop) (a b : ℕ) := ∀ z, Paid W P (a+b*z)

theorem split_line {a b : ℕ} (left : Line W P a (2*b))
    (right : Line W P (a+b) (2*b)) : Line W P a b := by
  intro z
  by_cases e : z%2=0
  · have eq : a+b*z=a+2*b*(z/2) := by
      calc
        _ = a+b*(2*(z/2)) := by rw [show 2*(z/2)=z by omega]
        _ = _ := by ring
    rw [eq]
    exact left (z/2)
  · have eq : a+b*z=a+b+2*b*(z/2) := by
      calc
        _ = a+b*(2*(z/2)+1) := by rw [show 2*(z/2)+1=z by omega]
        _ = _ := by ring
    rw [eq]
    exact right (z/2)

def Good (C : Chain) :=
  C.Valid ∧ C.Small ∧ OnFloor C.caller ∧
    (C.hops.all fun h => decide (OnFloor h.form)) = true

instance (C : Chain) : Decidable (Good C) := by unfold Good; infer_instance

theorem path (price : Face W) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (C : Chain) (ok : Good C) : Line W P C.caller.constant C.caller.slope := by
  intro z below
  refine Chain.pay_small inv ok.1 ok.2.1 z ?_ below
  intro h hm
  have on : OnFloor h.form := of_decide_eq_true (List.all_eq_true.mp ok.2.2.2 h hm)
  rw [price _ (on_floor on z), price _ (on_floor ok.2.2.1 z)]
  exact (Chain.small_values ok.2.1 z h hm).2.1

theorem adjacent (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (odd : w % 4 = 3) :
    P (w-1) ↔ P (3*w-1) := by
  have eq : shortcutStep (shortcutStep (w-1)) = shortcutStep (shortcutStep (3*w-1)) := by
    simp only [shortcutStep, Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    (Iff.trans (iff_of_eq (congrArg P eq)) ((inv _).trans (inv _)).symm)

theorem shift (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (pos : 0 < w) :
    P (2*w-1) ↔ P (3*w-1) := by
  have eq : shortcutStep (2*w-1) = 3*w-1 := by
    simp only [shortcutStep, Nat.even_iff]
    split <;> omega
  exact (inv _).trans (iff_of_eq (congrArg P eq))

def EitherSide (P : ℕ → Prop) (w : ℕ) :=
  (P (3*w-1) ↔ P (w-1)) ∨ (P (3*w-1) ↔ P (9*w-1))

theorem peel (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (pos : 0 < w)
    (ih : EitherSide P (3*w)) : EitherSide P (2*w) := by
  have a := shift inv pos
  have b := shift inv (w := 3*w) (by omega)
  have c := shift inv (w := 9*w) (by omega)
  rw [show 2*(3*w)=3*(2*w) by omega] at b
  rw [show 2*(9*w)=9*(2*w) by omega, show 3*(9*w)=9*(3*w) by omega] at c
  rcases ih with l|r
  · exact Or.inl (b.trans (l.trans a.symm))
  · exact Or.inr (b.trans (r.trans c.symm))

/-- No common bound on the two-adic valuation is assumed. -/
theorem fork (inv : ∀ n, P n ↔ P (shortcutStep n)) {w : ℕ} (pos : 0 < w) :
    EitherSide P w := by
  suffices all : ∀ x, 0 < x → ∀ p, p%2=1 → EitherSide P (p*x) by
    simpa only [one_mul] using all w pos 1 rfl
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx p hp
    by_cases ex : x%2=0
    · have sm := ih (x/2) (by omega) (by omega) (3*p) (by omega)
      rw [Nat.mul_assoc] at sm
      rw [show p*x=2*(p*(x/2)) from
        calc p*x = p*(2*(x/2)) := by rw [show 2*(x/2)=x by omega]
             _ = _ := by ring]
      exact peel inv (Nat.mul_pos (by omega) (by omega)) sm
    have odd : p*x%2=1 := by rw [Nat.mul_mod, hp, show x%2=1 by omega]
    by_cases e : (p*x)%4=3
    · exact Or.inl (adjacent inv e).symm
    · have j := adjacent inv (w := 3*(p*x)) (by omega)
      rw [show 3*(3*(p*x))=9*(p*x) by omega] at j
      exact Or.inr j

def Joins (f : Form) (j : ℕ) (x y : Form) :=
  0 < f.constant ∧ 2^j ∣ f.slope ∧ endpoint f j = x ∧ endpoint (upper f) j = y
instance (f : Form) (j : ℕ) (x y : Form) : Decidable (Joins f j x y) := by
  unfold Joins
  infer_instance

theorem labels (inv : ∀ n, P n ↔ P (shortcutStep n)) {f : Form} {j : ℕ}
    {x y : Form} (h : Joins f j x y) (z : ℕ) :
    (P (value f z) ↔ P (value x z)) ∧ (P (9*value f z-1) ↔ P (value y z)) := by
  obtain ⟨pos,div,rfl,rfl⟩ := h
  exact endpoints_labels inv pos div

def Less (b f : Form) :=
  OnFloor f ∧ f.constant < b.constant ∧ f.slope ≤ b.slope
instance (b f : Form) : Decidable (Less b f) := by unfold Less; infer_instance

theorem link (price : Face W) (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : Form} {z : ℕ} (bot : OnFloor b)
    (below : TriplingAgreementBelowWith W P (value b z))
    (f : Form) (j : ℕ) (x y : Form) (small : Less b f) (ok : Joins f j x y) :
    P (value x z) ↔ P (value y z) := by
  have hf := on_floor small.1 z
  have fee : W (value f z) < W (value b z) := by
    rw [price _ hf,price _ (on_floor bot z)]
    exact Nat.add_lt_add_of_lt_of_le small.2.1 (Nat.mul_le_mul_right z small.2.2)
  obtain ⟨lo,hi⟩ := labels inv ok z
  unfold Bottom at hf
  exact lo.symm.trans ((below _ (by omega) (by omega) fee).trans hi)

variable (price : Face W) (inv : ∀ n, P n ↔ P (shortcutStep n))

def buyer : Form := ⟨129265426,150994944⟩
def root : Form := ⟨151654,177147⟩
def leftArm : Form := ⟨4094657,4782969⟩
def midArm : Form := ⟨12283973,14348907⟩
def rightArm : Form := ⟨36851921,43046721⟩
def crossA : Form := ⟨454960,531441⟩
def crossB : Form := ⟨50552,59049⟩

include price inv in
theorem cell18 : Line W P 129265426 150994944 := by
  intro z below
  change TriplingAgreementBelowWith W P (value buyer z) at below
  change Q P (value buyer z)
  have base : Joins buyer 24 root midArm := by decide +kernel
  obtain ⟨lo,hi⟩ := labels inv base z
  have bb : OnFloor buyer := by decide
  have r := link price inv bb below ⟨109067698,127401984⟩ 19 root rightArm
    (by decide) (by decide +kernel)
  have l₁ := link price inv bb below ⟨64632340,75497472⟩ 23 crossA root
    (by decide) (by decide +kernel)
  have l₂ := link price inv bb below ⟨1136116,1327104⟩ 14 crossB crossA
    (by decide) (by decide +kernel)
  have l₃ := link price inv bb below ⟨1514827,1769472⟩ 16 crossB leftArm
    (by decide) (by decide +kernel)
  have l := l₁.symm.trans (l₂.symm.trans l₃)
  have f := fork inv (w := 27*value root z) (by unfold value root; dsimp; omega)
  unfold EitherSide at f
  rw [show 3*(27*value root z)-1=value midArm z by unfold value root midArm; dsimp; omega,
      show 27*value root z-1=value leftArm z by unfold value root leftArm; dsimp; omega,
      show 9*(27*value root z)-1=value rightArm z by unfold value root rightArm; dsimp; omega] at f
  refine lo.trans (Iff.trans ?_ hi.symm)
  rcases f with h|h
  · exact l.trans h.symm
  · exact r.trans h.symm


def cell16Route : Chain :=
  ⟨⟨34893586,37748736⟩,15,
    [⟨⟨29441458,31850496⟩,false,10,15⟩,
     ⟨⟨29441467,31850496⟩,false,15,17⟩],22⟩

include price inv in
theorem cell16 : Line W P 34893586 37748736 :=
  path price inv cell16Route (by decide +kernel)

def cell17aRoute : Chain :=
  ⟨⟨16019218,150994944⟩,15,
    [⟨⟨13516210,127401984⟩,false,10,19⟩],24⟩

include price inv in
theorem cell17a : Line W P 16019218 150994944 :=
  path price inv cell17aRoute (by decide +kernel)

def cell17bRoute : Chain :=
  ⟨⟨91516690,150994944⟩,23,
    [⟨⟨8144011,13436928⟩,true,10,1⟩,
     ⟨⟨45758395,75497472⟩,true,13,16⟩,
     ⟨⟨38608660,63700992⟩,true,11,11⟩,
     ⟨⟨1072459,1769472⟩,false,9,16⟩],24⟩

include price inv in
theorem cell17b : Line W P 91516690 150994944 :=
  path price inv cell17bRoute (by decide +kernel)

def cell19Route : Chain :=
  ⟨⟨53767954,301989888⟩,15,
    [⟨⟨45366706,254803968⟩,false,10,20⟩],25⟩

include price inv in
theorem cell19 : Line W P 53767954 301989888 :=
  path price inv cell19Route (by decide +kernel)

def cell20Route : Chain :=
  ⟨⟨204762898,603979776⟩,26,
    [⟨⟨24295636,71663616⟩,true,15,7⟩,
     ⟨⟨2399563,7077888⟩,false,10,17⟩],25⟩

include price inv in
theorem cell20 : Line W P 204762898 603979776 :=
  path price inv cell20Route (by decide +kernel)

def cell21Route : Chain :=
  ⟨⟨1110732562,1207959552⟩,27,
    [⟨⟨312393547,339738624⟩,false,22,22⟩],27⟩

include price inv in
theorem cell21 : Line W P 1110732562 1207959552 :=
  path price inv cell21Route (by decide +kernel)

def cell22Route : Chain :=
  ⟨⟨506752786,1207959552⟩,24,
    [⟨⟨285048532,679477248⟩,true,20,23⟩,
     ⟨⟨23754034,56623104⟩,false,21,20⟩,
     ⟨⟨240509611,573308928⟩,true,17,16⟩],25⟩

include price inv in
theorem cell22 : Line W P 506752786 1207959552 :=
  path price inv cell22Route (by decide +kernel)

def ray29Route : Chain :=
  ⟨⟨671122,1179648⟩,17,
    [⟨⟨83890,147456⟩,true,14,7⟩,
     ⟨⟨251668,442368⟩,false,7,12⟩],15⟩

include price inv in
theorem ray29 : Line W P 671122 1179648 :=
  path price inv ray29Route (by decide +kernel)

include price inv in
theorem high : Line W P 16019218 18874368 :=
  (split_line (a := 16019218) (b := 18874368)
    (split_line (a := 16019218) (b := 37748736)
    (split_line (a := 16019218) (b := 75497472)
    (cell17a price inv)
    (cell17b price inv))
    (split_line (a := 53767954) (b := 75497472)
    (split_line (a := 53767954) (b := 150994944)
    (cell19 price inv)
    (split_line (a := 204762898) (b := 301989888)
    (cell20 price inv)
    (split_line (a := 506752786) (b := 603979776)
    (cell22 price inv)
    (cell21 price inv))))
    (cell18 price inv)))
    (cell16 price inv))

theorem residue {a b x : ℕ} (ok : Line W P a b) (hx : x % b = a) : Paid W P x := by
  have eq : a + b * (x / b) = x := by rw [← hx, Nat.mod_add_div]
  have paid := ok (x/b)
  rw [eq] at paid
  exact paid

def Outside (x : ℕ) := x % 18874368 ≠ 16019218 ∧ x % 1179648 ≠ 671122

include price inv in
theorem reduced {x : ℕ} (outside : ¬ Outside x) : Paid W P x := by
  by_cases h : x%18874368=16019218
  · exact residue (high price inv) h
  · exact residue (ray29 price inv) (Classical.byContradiction fun hn => outside ⟨h,hn⟩)

theorem criterion (J : ℕ → ℕ) {R : ℕ → Prop} (hp : ∀ n, R n ↔ R (shortcutStep n)) :
    (∀ x, 0 < x → x % 9 = 1 → Q R x) ↔
      ∀ x, WalletUnifiedResidual.Residual J x → Outside x →
        Paid (WalletUnifiedResidual.V J) R x := by
  rw [WalletUnifiedResidual.criterion J hp]
  refine ⟨fun yes x res _ => yes x res,?_⟩
  intro solve x res
  by_cases h : Outside x
  · exact solve x res h
  · exact reduced (face J) hp h

theorem collatz_iff (J : ℕ → ℕ) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ x, WalletUnifiedResidual.Residual J x → Outside x →
        TriplingAgreementBelowWith (WalletUnifiedResidual.V J) ReachesOne x →
          Q ReachesOne x := by
  rw [WalletUnifiedResidual.collatz_iff J]
  refine ⟨fun yes x res _ => yes x res,?_⟩
  intro solve x res
  by_cases h : Outside x
  · exact solve x res h
  have hp (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact reduced (face J) hp h

#print axioms face
#print axioms on_floor
#print axioms split_line
#print axioms path
#print axioms adjacent
#print axioms shift
#print axioms peel
#print axioms fork
#print axioms labels
#print axioms link
#print axioms cell18
#print axioms cell16
#print axioms cell17a
#print axioms cell17b
#print axioms cell19
#print axioms cell20
#print axioms cell21
#print axioms cell22
#print axioms ray29
#print axioms high
#print axioms residue
#print axioms reduced
#print axioms criterion
#print axioms collatz_iff
end CollatzConjecture.WalletBottomFork
