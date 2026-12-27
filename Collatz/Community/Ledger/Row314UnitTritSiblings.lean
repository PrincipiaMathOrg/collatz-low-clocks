import Collatz.Community.Ledger.Row314SharedTritIntervals

namespace CollatzConjecture.Row314UnitTritSiblings
open Row314CriticalOriginal (old)
open Row314AffineWordReplay (run sound)
open Row314SharedTritIntervals (Anchor)
open private labels odd_prefix from Collatz.Community.Ledger.Row314SharedTritIntervals
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

structure Port where
  anchor : Anchor
  headClock : ℕ
  unitClock : ℕ

structure Chart where
  residue : ℕ
  depth : ℕ
  lower : Port
  upper : Port

def base (c : Chart) := 82+576*c.residue
def stride (c : Chart) := 576*3^c.depth
def buyer (c : Chart) (j : ℕ) := 82+576*(c.residue+3^c.depth*j)
private def first (p : Port) := 2^p.anchor.odds*p.anchor.first-1
private def delta (p : Port) := 2^p.anchor.odds*p.anchor.stride
private def output (clock a s : ℕ) := (run clock a s).getD (0,0)
private def unit (p : Port) := output p.unitClock (first p) (delta p)

private def Pays (c : Chart) (p : Port) (a s : ℕ) : Prop :=
  0<p.anchor.first ∧ 0<(unit p).1 ∧ (unit p).1%3≠0 ∧ (unit p).2%3=0 ∧
  6*(Row314SignBudget.fee*(unit p).1)≤7*base c ∧
  6*(Row314SignBudget.fee*(unit p).2)≤7*stride c ∧
  run p.unitClock (first p) (delta p)=some (unit p) ∧
  run p.headClock a s=some (output p.headClock a s) ∧
  run p.anchor.suffix (3^p.anchor.odds*p.anchor.first-1) (3^p.anchor.odds*p.anchor.stride)
    =some (output p.headClock a s)
private instance (c p a s) : Decidable (Pays c p a s) := by unfold Pays; infer_instance

def valid (c : Chart) : Bool := decide (Pays c c.lower (base c) (stride c) ∧
  Pays c c.upper (9*base c-1) (9*stride c))

private theorem label (c : Chart) (p : Port) (a s : ℕ) (ok : Pays c p a s)
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer c j)) : P (a+s*j) ↔ P 1 := by
  obtain ⟨pos,zp,zu,us,initial,next,unitWord,head,tail⟩ := ok
  let Z := (unit p).1+(unit p).2*j
  have zpos : 0<Z := Nat.add_pos_left zp _
  have zunit : Z%3≠0 := by simpa [Z,Nat.add_mod,Nat.mul_mod,us] using zu
  have B : buyer c j=base c+stride c*j := by unfold buyer base stride; ring
  have cash : 6*(Row314SignBudget.fee*Z)≤7*old (buyer c j) := by
    calc
      _ = 6*(Row314SignBudget.fee*(unit p).1)+(6*(Row314SignBudget.fee*(unit p).2))*j := by dsimp [Z]; ring
      _ ≤ 7*base c+(7*stride c)*j := Nat.add_le_add initial (Nat.mul_le_mul_right j next)
      _ = 7*buyer c j := by rw [B]; ring
      _ ≤ _ := Nat.mul_le_mul_left 7 (price_floor _)
  have zpaid := Row314SignBudget.interval inv below zpos zunit cash
  have move := labels inv p.unitClock (first p+delta p*j)
  rw [sound _ _ _ _ _ unitWord j] at move
  have paid := move.trans zpaid
  let u := p.anchor.first+p.anchor.stride*j
  have positive : 0<u := Nat.add_pos_left pos _
  have two : 0<2^p.anchor.odds*p.anchor.first := Nat.mul_pos (by positivity) pos
  have three : 0<3^p.anchor.odds*p.anchor.first := Nat.mul_pos (by positivity) pos
  have lift2 : 2^p.anchor.odds*u-1=first p+delta p*j := by
    unfold u first delta; rw [Nat.mul_add,←Nat.mul_assoc]; omega
  have lift3 : 3^p.anchor.odds*u-1=(3^p.anchor.odds*p.anchor.first-1)+(3^p.anchor.odds*p.anchor.stride)*j := by
    dsimp [u]; rw [Nat.mul_add,←Nat.mul_assoc]; omega
  have initial_word := labels inv p.anchor.odds (2^p.anchor.odds*u-1)
  rw [odd_prefix p.anchor.odds u positive,lift2,lift3] at initial_word
  have end_ := labels inv p.anchor.suffix ((3^p.anchor.odds*p.anchor.first-1)+(3^p.anchor.odds*p.anchor.stride)*j)
  rw [sound _ _ _ _ _ tail j] at end_
  have start := labels inv p.headClock (a+s*j)
  rw [sound _ _ _ _ _ head j] at start
  exact start.trans (end_.symm.trans (initial_word.symm.trans paid))

theorem original (c : Chart) (ok : valid c=true) {P : ℕ → Prop}
    (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer c j)) : ThreeLowPairRank.Q P (buyer c j) := by
  unfold valid at ok
  obtain ⟨lo,hi⟩ := of_decide_eq_true ok
  have left := label c c.lower _ _ lo inv j below
  have right := label c c.upper _ _ hi inv j below
  have B : buyer c j = base c+stride c*j := by unfold buyer base stride; ring
  change P (buyer c j) ↔ P (9*buyer c j-1)
  rw [B,Nat.mul_add,←Nat.mul_assoc]
  have pos : 0<base c := by unfold base; omega
  have H : 9*base c+9*stride c*j-1=9*base c-1+9*stride c*j := by omega
  rw [H]
  exact left.trans right.symm

def extra : Chart := ⟨3831919740059837384218378194669641663752902594378641938501275391563833865715573537433117185581589945976984827892872733394785015940726799920362746318742743639567472864241982314069582740555597260878424078929390645003610589791384879664149029502591544276265884759178536381293095430431752593613019953427239400638162538873368301576221976547634293803293066914675263720347296019862387098387652492698021954628347142483950901990787044265640218315262877006210600114771420759146320618084673954974255071165659697459781815920118946745190486723823358467301594428197381322020881978647679066438188374686907660047715272042365658018908899910559052755302082336884367325546522020704145502842717951942705727933027100277989128165188294947037332277605642733517724314416403592978404223514758495879098360619074381366069548971362727803798027887732071609691697549458646,1765,⟨⟨1764,179,6144,5⟩,0,0⟩,⟨⟨1766,179,6144,5⟩,0,0⟩⟩
theorem extra_original {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : Row314CommonRank.Below old P (buyer extra j)) : ThreeLowPairRank.Q P (buyer extra j) :=
  original extra (by decide +kernel) inv j below

#print axioms original
#print axioms extra_original
end CollatzConjecture.Row314UnitTritSiblings
