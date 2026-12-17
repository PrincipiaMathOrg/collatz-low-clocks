import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314RunOneSourceIndex
import Collatz.Community.Ledger.Row314RunOneSourceOriginal
import Collatz.Community.Ledger.Row314RunOneSourceStock

namespace CollatzConjecture.Row314Legacy66OriginalClient

open Row314RunOneSourceOriginal (stock)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem wallet (k : ℕ) : stock (15542005616346761355739673515720329010 + 30281475278975114729589854592011599872*k) = (15542005616346761355739673515720329010 + 30281475278975114729589854592011599872*k) := by
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420,.b41472_40420Path,
    Row314JointInterior.b41472_40420[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (15542005616346761355739673515720329010 + 30281475278975114729589854592011599872*k) % 38654705664 = 76329142066 % 38654705664
  omega

private theorem lower (k : ℕ) : Row314SmallerTransfers.Meets (4579860451209561396589971250 + 8923232590303029767153123328*k) (15542005616346761355739673515720329010 + 30281475278975114729589854592011599872*k) :=
  ⟨44, 82, (Row314AffineWordReplay.sound 44 4579860451209561396589971250 8923232590303029767153123328 907731758845461641822210 1768591357765866863198208 (by decide +kernel) k).trans
    (Row314AffineWordReplay.sound 82 15542005616346761355739673515720329010 30281475278975114729589854592011599872 907731758845461641822210 1768591357765866863198208 (by decide +kernel) k).symm⟩

private theorem upper (k : ℕ) : Row314SmallerTransfers.Meets (41218744060886052569309741249 + 80309093312727267904378109952*k) (139878050547120852201657061641482961089 + 272533277510776032566308691328104398848*k) :=
  ⟨77, 115, (Row314AffineWordReplay.sound 77 41218744060886052569309741249 80309093312727267904378109952 3316158479232322983577118 6461081889226673298932241 (by decide +kernel) k).trans
    (Row314AffineWordReplay.sound 115 139878050547120852201657061641482961089 272533277510776032566308691328104398848 3316158479232322983577118 6461081889226673298932241 (by decide +kernel) k).symm⟩

/-- Earlier original stock and two physical comparisons on the possible issuing class. -/
theorem paid {h : ℕ} (k : ℕ) (atS : Row314CommonRank.parent h = (4579860451209561396589971250 + 8923232590303029767153123328*k)) :
    Row314CommonRank.Paid stock h := by
  have src : Row314RunOneSourceStock.source (4622956448292200 + 9007199254740992*k) = (4579860451209561396589971250 + 8923232590303029767153123328*k) := by
    unfold Row314RunOneSourceStock.source
    omega
  have earlier : stock (15542005616346761355739673515720329010 + 30281475278975114729589854592011599872*k) < stock (4579860451209561396589971250 + 8923232590303029767153123328*k) := by
    have price : stock (Row314RunOneSourceStock.source (4622956448292200 + 9007199254740992*k)) =
        2^65 * (Row314RunOneSourceStock.source (4622956448292200 + 9007199254740992*k)) :=
      Row314RunOneSourceStock.source_stock _
    rw [wallet, ← src, price, src]
    omega
  have hi := upper k
  have ub : 9*(4579860451209561396589971250 + 8923232590303029767153123328*k)-1 = (41218744060886052569309741249 + 80309093312727267904378109952*k) := by omega
  have ud : 9*(15542005616346761355739673515720329010 + 30281475278975114729589854592011599872*k)-1 = (139878050547120852201657061641482961089 + 272533277510776032566308691328104398848*k) := by omega
  rw [←ub, ←ud] at hi
  refine Or.inr (Or.inr (Or.inl ⟨(15542005616346761355739673515720329010 + 30281475278975114729589854592011599872*k), by omega, by omega, ?_, ?_, ?_⟩))
  · simpa only [atS] using earlier
  · simpa only [atS] using lower k
  · simpa only [atS] using hi

/-- Every buyer in the progression, including its least positive representative. -/
theorem raw (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x)) (n : ℕ)
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(137654715721508862539+147573952589676412928*n))) :
    ThreeLowPairRank.Q P (82+576*(137654715721508862539+147573952589676412928*n)) := by
  have addr : 137654715721508862539 + 147573952589676412928*n =
      14923 + 16384*(8401777082611624 + 9007199254740992*n) := by omega
  rw [addr] at prior ⊢
  refine Row314RunOneSourceOriginal.original (8401777082611624 + 9007199254740992*n) ?_ inv prior
  intro h t at_source hit
  obtain ⟨k,rfl⟩ := Row314RunOneSourceIndex.source_parameter (r := 4622956448292200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hit
  apply Or.inl
  apply paid k
  change Row314CommonRank.parent h = 273737926450 +
    990677827584*(4622956448292200+9007199254740992*k) at at_source
  rw [at_source]
  omega

/-- All 75 legacy rows have this same residue modulo 2^67. -/
theorem of_residue {u : ℕ} (residue : u % 147573952589676412928 = 137654715721508862539)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*u)) :
    ThreeLowPairRank.Q P (82+576*u) := by
  have h := Nat.mod_add_div u 147573952589676412928
  rw [residue] at h
  have prior' : Row314CommonRank.Below Row314CriticalOriginal.old P
      (82+576*(137654715721508862539+147573952589676412928*(u/147573952589676412928))) := by
    rw [h]
    exact prior
  have result := raw P inv (u / 147573952589676412928) prior'
  simpa only [h] using result

#print axioms of_residue
#print axioms raw
end CollatzConjecture.Row314Legacy66OriginalClient
