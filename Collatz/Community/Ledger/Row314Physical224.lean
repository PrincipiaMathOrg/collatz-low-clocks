import Collatz.Community.Ledger.ThreeRow224Closed
namespace CollatzConjecture.Row314Physical224
open ThreeRow224Price (Live live_of_cheap)
open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
set_option maxRecDepth 60000
set_option maxHeartbeats 38000000

abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)
abbrev Row (b : ℕ) := b%288=244 ∨ b%288=82
def Supply (P : ℕ → Prop) (H : ℕ) : Prop :=
  ∀ b, Live b → b%288=82 → b < H → Q P b

variable {P : ℕ → Prop} {H b : ℕ}

theorem three (inv : Inv P) (stock : Supply P H)
    (row : Row b) (cheap : Cheap7 b) (lo : b%64≠20) (room : 2^77*b < H) : Q P b := by
  rcases row with r|r
  · obtain ⟨t,rfl⟩ : ∃ t, b=244+576*t := ⟨b/576,by omega⟩
    obtain ⟨i,n,index,phase,fee⟩ := Row224HeightThreeComplete.select t
    apply Row224HeightThreeDAG.Node.pay (Row224HeightThreeTable.table_paid inv i n index) phase
    intro c cheap row pos unit size
    exact stock c (live_of_cheap cheap (Or.inr row)) row
      ((size.trans (Nat.mul_le_mul_right _ fee)).trans_lt room)
  exact stock b (live_of_cheap cheap (Or.inr r)) r (by omega)

theorem four (inv : Inv P) (stock : Supply P H)
    (row : Row b) (cheap : Cheap7 b) (lo : b%128≠20) (room : 2^106*b < H) : Q P b := by
  by_cases small : b%64≠20
  · exact three inv stock row cheap small (by omega)
  obtain ⟨t,rfl⟩ : ∃ t, b=1108+1152*t := ⟨b/1152,by rcases row with h|h <;> omega⟩
  apply Row224HeightFourCover.pay inv t
  intro c ok tag _ _ le
  change c ≤ 2^29*(1108+1152*t) at le
  apply three inv stock (tag.imp And.left id) ok _ (by omega)
  rcases tag with ⟨_,no⟩|r
  · exact no (64,20) (by decide)
  omega

theorem five (inv : Inv P) (stock : Supply P H)
    (row : Row b) (cheap : Cheap7 b) (lo : b%256≠20) (room : 2^134*b < H) : Q P b := by
  by_cases small : b%128≠20
  · exact four inv stock row cheap small (by omega)
  obtain ⟨t,rfl⟩ : ∃ t, b=1684+2304*t := ⟨b/2304,by rcases row with h|h <;> omega⟩
  apply Row224HeightFiveCover.pay inv t
  intro c ok tag _ _ le
  change c ≤ 2^28*(1684+2304*t) at le
  apply four inv stock (tag.imp And.left id) ok _ (by omega)
  rcases tag with ⟨_,no⟩|r
  · exact no (128,20) (by decide)
  omega

theorem top (inv : Inv P) (stock : Supply P H)
    (row : b%288=244) (low : b%1024≠20) (room : 2^164*b < H) : Q P b := by
  by_cases small : b%256≠20
  · exact five inv stock (Or.inl row) (Or.inl ⟨row,by omega⟩) small (by omega)
  by_cases six : b%512=276
  · obtain ⟨t,rfl⟩ : ∃ t, b=2836+4608*t := ⟨b/4608,by omega⟩
    apply Row224HeightSixFullCover.pay inv t
    intro c ok tag _ _ le
    apply five inv stock (tag.imp And.left id) ok _ (by omega)
    rcases tag with ⟨r,no⟩|r
    · have a : c%512≠276 := no (512,276) (by decide)
      have e : c%1024≠532 := no (1024,532) (by decide)
      rcases ok with ⟨_,lo⟩|⟨bad,_⟩|⟨bad,_⟩ <;> omega
    omega
  obtain ⟨t,rfl⟩ : ∃ t, b=532+9216*t := ⟨b/9216,by omega⟩
  apply Row224HeightSevenCover.pay inv t
  intro c ok tag _ _ le
  change c ≤ 2^30*(532+9216*t) at le
  apply five inv stock (tag.imp And.left id) ok _ (by omega)
  rcases tag with ⟨_,no⟩|r
  · exact no (256,20) (by decide)
  omega

theorem live (inv : Inv P) (stock : Supply P H)
    (act : Live b) (room : 2^164*b < H) : Q P b := by
  rcases act.2 with row|row
  · apply top inv stock row _ room
    rcases act.1 with ⟨k,e,lo⟩|⟨i,e,_⟩|⟨h,e,_⟩ <;> omega
  exact stock b act row (by omega)

#print axioms three
#print axioms four
#print axioms five
#print axioms top
#print axioms live
end CollatzConjecture.Row314Physical224
