import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.Row314PositiveFloor

namespace CollatzConjecture.Row314Foot127TernaryStock

open Row314CommonRank (Paid parent)
open Row314TwoFamilyIndependentPointed (fee)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high fee
abbrev ray (k : ℕ) := 7892904754 + 14693280768*k

/-- The full physical family uses Foot slot 16 at the natural book index 2*k. -/
theorem ray_ticket (k : ℕ) : Row314PositiveFloor.Ticket (ray k) := by
  refine ⟨by dsimp [ray]; omega, by unfold Row314OwnThreeFourFive.Raised; dsimp [ray]; omega, ?_⟩
  apply Or.inr
  apply Or.inl
  refine ⟨95159+177147*k, ?_, ?_⟩
  · change ray k = 82+288*(127+288*(95159+177147*k))
    dsimp [ray]; omega
  · refine ⟨Row314FootRank.b729_54, .of729_54,
      Row314FootRank.b729_54[16]'(by decide +kernel), List.getElem_mem (by decide +kernel), ?_⟩
    change (82+288*(226+512*(95159+177147*k))) % 13060694016 = 14031830674 % 13060694016
    omega

theorem ray_stock (k : ℕ) : stock (ray k) = ray k := by
  have ht := ray_ticket k
  exact stock_floor ht.1 ht.2.1 ht.2.2

abbrev issuer (j : ℕ) := 1179935+7558272*j
abbrev source (j : ℕ) := 339821362+2176782336*j

theorem parent_issuer (j : ℕ) : parent (issuer j) = source j := by
  change 82+288*(1179935+7558272*j) = 339821362+2176782336*j
  omega

theorem source_le_stock (j : ℕ) : source j ≤ stock (source j) := by
  have live : ThreeRow224Price.Live (source j) := by
    rw [← parent_issuer]
    apply donorLive (issuer j) <;> dsimp [issuer] <;> omega
  unfold stock Row314CostedPointed.oldWeight Row314TariffBottom.weight
  rw [ThreeRow314Price.at_open314 live (by dsimp [source]; omega)]
  exact Nat.le_mul_of_pos_left _ (positive _)

abbrev input (n : ℕ) := 5022602706352130597429420945940+10301051460877537453973547267843*n
abbrev bookIndex (n : ℕ) := 618083052938444086184230457966+1267650600228229401496703205376*n

private theorem segment (k a s d b e n : ℕ)
    (hs : s=2^k*d) (ha : shortcutStep^[k] a=b) (hd : shortcutSlope k a*d=e) :
    shortcutStep^[k] (a+s*n) = b+e*n := by
  rw [hs,Nat.mul_assoc,shortcutIterate_add_pow,ha,←Nat.mul_assoc,hd]

private theorem lower (n : ℕ) : shortcutStep^[98] (ray (bookIndex n)) = source (input n) := by
  have origin : ray (bookIndex n) = 9081667834767166379374087892919553102642+18625946184877099475703659622955135008768*n := by dsimp [ray,bookIndex]; omega
  have target : source (input n) = 10933112851933112880449490521830942737202+22423146862265218588988030703901703221248*n := by dsimp [source,input]; omega
  rw [origin,target]
  rw [show 98 = 78+20 by decide, Function.iterate_add_apply]
  rw [segment 20 9081667834767166379374087892919553102642 18625946184877099475703659622955135008768 17763086495282268024161967871623168 170473545066568504185886547085128368112 349630831486640881519580013617158815744 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 78 = 58+20 by decide, Function.iterate_add_apply]
  rw [segment 20 170473545066568504185886547085128368112 349630831486640881519580013617158815744 333433944212571031112270368210944 6998374111520291163518133478190311538687 14353237968448109868972222216943775514624 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 58 = 38+20 by decide, Function.iterate_add_apply]
  rw [segment 20 6998374111520291163518133478190311538687 14353237968448109868972222216943775514624 13688314407775983685466978280013824 23271390613948045371945541469945766432216287 47728201153016853016916750267358011587559424 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 38 = 18+20 by decide, Function.iterate_add_apply]
  rw [segment 20 23271390613948045371945541469945766432216287 47728201153016853016916750267358011587559424 45517159607903340355793714778287898624 3931481392945341485504185519005282102744884 8063228273061253034007789191829366377545728 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 18 3931481392945341485504185519005282102744884 8063228273061253034007789191829366377545728 30758774845356952796965748565022912512 10933112851933112880449490521830942737202 22423146862265218588988030703901703221248 n (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem upper (n : ℕ) : shortcutStep^[98] (9*ray (bookIndex n)-1) = 9*source (input n)-1 := by
  have origin : 9*ray (bookIndex n)-1 = 81735010512904497414366791036275977923777+167633515663893895281332936606596215078912*n := by dsimp [ray,bookIndex]; omega
  have target : 9*source (input n)-1 = 98398015667398015924045414696478484634817+201808321760386967300892276335115328991232*n := by dsimp [source,input]; omega
  rw [origin,target]
  rw [show 98 = 78+20 by decide, Function.iterate_add_apply]
  rw [segment 20 81735010512904497414366791036275977923777 167633515663893895281332936606596215078912 159867778457540412217457710844608512 18941505007396500465098505231680929790 38847870165182320168842223735239868416 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 78 = 58+20 by decide, Function.iterate_add_apply]
  rw [segment 20 18941505007396500465098505231680929790 38847870165182320168842223735239868416 37048216023619003456918929801216 20995122334560873490554400434570934616063 43059713905344329606916666650831326543872 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 58 = 38+20 by decide, Function.iterate_add_apply]
  rw [segment 20 20995122334560873490554400434570934616063 43059713905344329606916666650831326543872 41064943223327951056400934840041472 69814171841844136115836624409837299296648863 143184603459050559050750250802074034762678272 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  rw [show 38 = 18+20 by decide, Function.iterate_add_apply]
  rw [segment 20 69814171841844136115836624409837299296648863 143184603459050559050750250802074034762678272 136551478823710021067381144334863695872 11794444178836024456512556557015846308234650 24189684819183759102023367575488099132637184 n (by decide +kernel) (by decide +kernel) (by decide +kernel)]
  exact segment 18 11794444178836024456512556557015846308234650 24189684819183759102023367575488099132637184 92276324536070858390897245695068737536 98398015667398015924045414696478484634817 201808321760386967300892276335115328991232 n (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem contacts (n : ℕ) :
    shortcutStep^[98] (ray (bookIndex n)) = source (input n) ∧
    shortcutStep^[98] (9*ray (bookIndex n)-1) = 9*source (input n)-1 :=
  ⟨lower n,upper n⟩

/-- Straight original-stock purchase for every natural input on this pure ternary class. -/
theorem paid (n : ℕ) : Paid stock (issuer (input n)) := by
  obtain ⟨lo,hi⟩ := contacts n
  have cheap : stock (ray (bookIndex n)) < stock (source (input n)) := by
    rw [ray_stock]
    exact (show ray (bookIndex n) < source (input n) by dsimp [ray,bookIndex,source,input]; omega).trans_le
      (source_le_stock (input n))
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [parent_issuer]
  refine ⟨ray (bookIndex n), by dsimp [ray]; omega, by dsimp [ray]; omega, cheap, ?_, ?_⟩
  · exact ⟨0,98,lo.symm⟩
  · exact ⟨0,98,hi.symm⟩

end CollatzConjecture.Row314Foot127TernaryStock
