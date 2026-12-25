import Collatz.Community.Ledger.Row314CarrySixSource
import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw53TwoSixImages
open Row314RegisteredCarryCharts (FootEntry source buyer)
open Row314DirectAffineCoupons (Form val stock grant valid cut)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

private theorem original_of_wallet (r m clk : ℕ) (d : Form) (cross : Bool)
    (price : ∀ j, stock (val d j) = 2^30 * val d j)
    (verified : valid (cut source r m) d 24 clk (2^30) cross = true)
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+m*j))) :
    ThreeLowPairRank.Q P (buyer (r+m*j)) := by
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(r+m*j)) _ inv below
  intro h v addr param
  have hv : v=r+m*j := by omega
  subst v
  apply Row314RunOneSourceOriginalClient.funded_of_witness addr
    (Row314RunOneSourceOriginalClient.selected_stock _)
  change Row314DirectAffineCoupons.Bought (val source (r+m*j))
  rw [← Row314DirectAffineCoupons.val_cut]
  exact grant (fun k => (price k).le) verified j

private def f1512 : FootEntry :=
  ⟨⟨1245106,1119744⟩,Row314FootRank.b243_27[0]'(by decide +kernel),
    ⟨Row314FootRank.b243_27,.b243_27,.of243_27,by decide +kernel,List.getElem_mem (by decide +kernel)⟩⟩

theorem wallet1512 (j : ℕ) : stock (3265442604933762256786+42501298345826806923264*j) = 2^30 * (3265442604933762256786+42501298345826806923264*j) := by
  have ownerEq : value f1512.owner (692037498672010+9007199254740992*j) = 123919282+63700992*(12164721656342+158329674399744*j) := by
    change 1245106+1119744*(692037498672010+9007199254740992*j) = _
    omega
  have cheap : Row314TwoFamilyLower.SixImages (value f1512.owner (692037498672010+9007199254740992*j)) := by
    rw [ownerEq]
    exact .ray0 _ (by omega)
  have childEq : value f1512.helper.form (692037498672010+9007199254740992*j) = 3265442604933762256786+42501298345826806923264*j := by
    change 5246866+4718592*(692037498672010+9007199254740992*j) = _
    omega
  have paid := Row314CarrySixSource.image f1512 (692037498672010+9007199254740992*j) cheap (by rw [childEq]; omega)
  rwa [childEq] at paid

theorem raw1512 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1512+19683*j))) :
    ThreeLowPairRank.Q P (buyer (1512+19683*j)) :=
  original_of_wallet 1512 19683 72 (3265442604933762256786,42501298345826806923264) false wallet1512 (by decide +kernel) j inv below

theorem original1512 (g : Guard) (hg : g ∈ guards) (i : ℕ) (cell : raw g.nativeRow i % 19683 = 1512)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at below ⊢
  have addr : raw g.nativeRow i = 1512+19683*(raw g.nativeRow i / 19683) := by omega
  rw [addr] at below ⊢
  exact raw1512 _ inv below

#print axioms original1512

private def f7712 : FootEntry :=
  ⟨⟨6396850,3359232⟩,Row314FootRank.b729_659[0]'(by decide +kernel),
    ⟨Row314FootRank.b729_659,.b729_659,.of729_659,by decide +kernel,List.getElem_mem (by decide +kernel)⟩⟩

theorem wallet7712 (j : ℕ) : stock (51158134231660775276313490+130563988518379950868267008*j) = 2^30 * (51158134231660775276313490+130563988518379950868267008*j) := by
  have ownerEq : value f7712.owner (56467822560183178+144115188075855872*j) = 6107508658+3057647616*(62037402715043+158329674399744*j) := by
    change 6396850+3359232*(56467822560183178+144115188075855872*j) = _
    omega
  have cheap : Row314TwoFamilyLower.SixImages (value f7712.owner (56467822560183178+144115188075855872*j)) := by
    rw [ownerEq]
    exact .ray9 _ (by omega)
  have childEq : value f7712.helper.form (56467822560183178+144115188075855872*j) = 51158134231660775276313490+130563988518379950868267008*j := by
    change 1725201298+905969664*(56467822560183178+144115188075855872*j) = _
    omega
  have paid := Row314CarrySixSource.image f7712 (56467822560183178+144115188075855872*j) cheap (by rw [childEq]; omega)
  rwa [childEq] at paid

theorem raw7712 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (7712+19683*j))) :
    ThreeLowPairRank.Q P (buyer (7712+19683*j)) :=
  original_of_wallet 7712 19683 82 (51158134231660775276313490,130563988518379950868267008) false wallet7712 (by decide +kernel) j inv below

theorem original7712 (g : Guard) (hg : g ∈ guards) (i : ℕ) (cell : raw g.nativeRow i % 19683 = 7712)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at below ⊢
  have addr : raw g.nativeRow i = 7712+19683*(raw g.nativeRow i / 19683) := by omega
  rw [addr] at below ⊢
  exact raw7712 _ inv below

#print axioms original7712
end CollatzConjecture.Row314Raw53TwoSixImages
