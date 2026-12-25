import Collatz.Community.Ledger.B09RankPeel

/-! One common tripling comparison for all remaining starts. In the
reduced price range, the smaller argument v satisfies 7*v < H, and
the equivalent Q(c) has both arguments strictly below H. -/
namespace CollatzConjecture.B09RankTriple
open AdjacentSmoothTransport B09BottomDescent B09DirectRank B09RankPeel
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

/-- The true price at each common argument. The first two cases
use the companion of the start. The last uses the start itself. -/
def AtRank (n r v : ℕ) :=
  (2*n+1=3*v ∧ r=49*v+343 ∧ (v%3=2 ∨ v%9=3)) ∨
  (2*n+1=3*v ∧ r=28*v+140 ∧ v%3=1) ∨
  (n=3*v ∧ r=111*v+333)

theorem address {y n r : ℕ} (s : Start y n r) :
    ∃ v c : ℕ, AtRank n r v ∧ v%8=5 ∧ c%6=4 ∧ 4*c=3*v+1 ∧
      28*v+140≤r ∧ 37*(c/2)+333<r ∧ 37*((v+1)/2)+333<r := by
  cases s with
  | @u x h bit tr =>
    refine ⟨2*x-7,(3*x-10)/2,Or.inl ?_,?_⟩ <;> omega
  | @a x h bit tr =>
    refine ⟨(4*x-9)/3,x-2,Or.inr (Or.inr ?_),?_⟩ <;> omega
  | @b x h bit =>
    refine ⟨6*x-5,(9*x-7)/2,Or.inr (Or.inl ?_),?_⟩ <;> omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem translate {c v : ℕ} (low : v%8=5) (eq : 4*c=3*v+1) :
    (P v ↔ P c) ∧ (P (3*v) ↔ P (9*c-1)) := by
  have lo := odd_label inv (x:=v) (y:=2*c) (by omega) (by omega)
  have a := odd_label inv (x:=3*v) (y:=6*c-1) (by omega) (by omega)
  have b := odd_label inv (x:=6*c-1) (y:=9*c-1) (by omega) (by omega)
  exact ⟨lo.trans (double_label inv _),a.trans b⟩

theorem common {H y n r : ℕ} (paid : Paid P H) (base : 2048*1100<H)
    (s : Start y n r) (prev : Tests P (r-1))
    (companion : P n ↔ P (2*n+1)) (bad : ¬(P n ↔ P 1)) :
    ∃ v c : ℕ, AtRank n r v ∧ v%8=5 ∧ c%6=4 ∧ 4*c=3*v+1 ∧ 28*v+140≤r ∧
      (P (v-1) ↔ P 1) ∧ (P v ↔ P 1) ∧ (P (v+1) ↔ P 1) ∧
      (P (3*v) ↔ P n) ∧ ¬(P (3*v) ↔ P v) ∧ ¬Q P c ∧
      (c<H → ¬Bottom c) := by
  obtain ⟨v,c,atR,low,ct,e,fee,cp,vp⟩ := address s
  obtain ⟨lo,hi⟩ := translate inv low e
  have oneC : P c ↔ P 1 := by
    rw [show c=2*(c/2) by omega,double_label inv]
    exact cover inv paid base prev (by omega) (by omega)
  have oneV := lo.trans oneC
  have high : P (3*v) ↔ P n := by
    rcases atR with a|a|a
    · rw [←a.1];exact companion.symm
    · rw [←a.1];exact companion.symm
    · rw [←a.1]
  have f : ¬Q P c := fun h => bad (high.symm.trans (hi.trans (h.symm.trans oneC)))
  refine ⟨v,c,atR,low,ct,e,fee,?_,oneV,?_,high,
    fun h => bad (high.symm.trans (h.trans oneV)),f,
    fun l k => f (paid c (by omega) k l)⟩
  · rw [show v-1=2*((v-1)/2) by omega,double_label inv]
    exact cover inv paid base prev (by omega) (by omega)
  · rw [show v+1=2*((v+1)/2) by omega,double_label inv]
    exact cover inv paid base prev (by omega) (by omega)

/-- A small slice of tripling suffices for the original three
tests without enlarging their limit or assuming any other tests. -/
theorem reduce {H L : ℕ} (paid : Paid P H) (base : 2048*1100<H) (fee : L<4*H)
    (rest : ∀ v c : ℕ, v%8=5 → c%6=4 → 4*c=3*v+1 → 28*v+140≤L →
      7*v<H → 9*c<H → ¬Bottom c →
      (P (v-1) ↔ P 1) → (P v ↔ P 1) → (P (v+1) ↔ P 1) → (P (3*v) ↔ P v)) :
    Tests P L := by
  by_contra fail
  obtain ⟨y,n,r,_,_,s,l,pr,_,_,_,eq,bad⟩ := B09RankPeel.first inv paid base fail
  obtain ⟨v,c,_,bit,ct,e,cost,lo,mid,hi,_,ne,_,out⟩ := common inv paid base s pr eq bad
  have room : 9*c<H := by clear * - e cost l fee;omega
  exact ne (rest v c bit ct e (by omega) (by omega) room (out (by omega)) lo mid hi)

/-- Under the larger original prices, the common comparison
still lies below H/6. -/
theorem oldPrice {j : ℕ} (paid : Paid P (b9 j)) (large : 7≤j)
    (L : ℕ) (fee : 9*L≤196*(48341+59049*j+16))
    (rest : ∀ v c : ℕ, v%8=5 → c%6=4 → 4*c=3*v+1 → 28*v+140≤L →
      6*v<b9 j → 8*c<b9 j → ¬Bottom c →
      (P (v-1) ↔ P 1) → (P v ↔ P 1) → (P (v+1) ↔ P 1) → (P (3*v) ↔ P v)) :
    Tests P L := by
  have base : 2048*1100<b9 j := by unfold b9;omega
  by_contra fail
  obtain ⟨y,n,r,_,_,s,l,pr,_,_,_,eq,bad⟩ := B09RankPeel.first inv paid base fail
  obtain ⟨v,c,_,bit,ct,e,cost,lo,mid,hi,_,ne,_,out⟩ := common inv paid base s pr eq bad
  have room : 6*v<b9 j ∧ 8*c<b9 j := by unfold b9;clear * - e cost l fee;omega
  exact ne (rest v c bit ct e (by omega) room.1 room.2 (out (by omega)) lo mid hi)

#print axioms address
#print axioms translate
#print axioms common
#print axioms reduce
#print axioms oldPrice
end CollatzConjecture.B09RankTriple
