import Collatz.Community.Ledger.WalletPoleFullCylinder
import Collatz.Community.Ledger.WalletPoleUniformPrices
namespace CollatzConjecture.WalletPoleOriginalCylinders
open Row314PrepaidFrontier (old)
open WalletFivePolePurchases (native paid)
open Row314CostedPointed (K)
open WalletPoleUniformCells
set_option maxRecDepth 40000
set_option exponentiation.threshold 2500
theorem original_237093 (g k : ℕ) (room : 41+2*g≤k) :
    ∃ a, a<3^k*3^26 ∧ ∀ t,∃ v,
      let u:=a+3^k*3^26*t
      2^g*old (1363279869121330+7703510787293184*v)<old (742556943154+1190155742208*u) ∧
      shortcutStep^[42+k+29] (1363279869121330+7703510787293184*v)=742556943154+1190155742208*u ∧
      shortcutStep^[42+k+29] (9*(1363279869121330+7703510787293184*v)-1)=9*(742556943154+1190155742208*u)-1 ∧
      ∀ h,Row314CommonRank.parent h=742556943154+1190155742208*u → Row314CommonRank.Paid old h := by
  obtain ⟨a,small,all⟩:=WalletPoleFullCylinder.cylinder valid_237093 (by decide +kernel) g k room
  refine ⟨a,small,?_⟩
  intro t
  obtain ⟨v,gain,lo,hi⟩:=all t
  let u:=a+3^k*3^26*t
  change 2^g*(1363279869121330+7703510787293184*v)<742556943154+1190155742208*u at gain
  have dp := WalletActualPolePrices.unit_237093 (92782+524288*v)
  rw [show 7892904754+14693280768*(92782+524288*v)=1363279869121330+7703510787293184*v by ring] at dp
  have bp := WalletActualPolePrices.unit_237093 (50+81*u)
  rw [show 7892904754+14693280768*(50+81*u)=742556943154+1190155742208*u by ring] at bp
  have feeD := native (by omega) dp
  have feeB := native (by omega) bp
  have cash : 2^g*old (1363279869121330+7703510787293184*v)<old (742556943154+1190155742208*u) := by
    rw [feeD,feeB,show 2^g*(K*(1363279869121330+7703510787293184*v))=K*(2^g*(1363279869121330+7703510787293184*v)) by ring]
    exact Nat.mul_lt_mul_of_pos_left gain (Nat.succ_pos _)
  refine ⟨v,cash,lo,hi,?_⟩
  intro h loc
  apply paid (j:=42+k+29) (D:=1363279869121330+7703510787293184*v) (by omega) (by omega) _ lo hi loc
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^g)).trans_lt cash
#print axioms original_237093
theorem original_1521168 (g k : ℕ) (room : 45+2*g≤k) :
    ∃ a, a<3^k*3^26 ∧ ∀ t,∃ v,
      let u:=a+3^k*3^26*t
      2^g*old (1363279869121330+7703510787293184*v)<old (1887918031666+3570467226624*u) ∧
      shortcutStep^[46+k+29] (1363279869121330+7703510787293184*v)=1887918031666+3570467226624*u ∧
      shortcutStep^[46+k+29] (9*(1363279869121330+7703510787293184*v)-1)=9*(1887918031666+3570467226624*u)-1 ∧
      ∀ h,Row314CommonRank.parent h=1887918031666+3570467226624*u → Row314CommonRank.Paid old h := by
  obtain ⟨a,small,all⟩:=WalletPoleFullCylinder.cylinder valid_1521168 (by decide +kernel) g k room
  refine ⟨a,small,?_⟩
  intro t
  obtain ⟨v,gain,lo,hi⟩:=all t
  let u:=a+3^k*3^26*t
  change 2^g*(1363279869121330+7703510787293184*v)<1887918031666+3570467226624*u at gain
  have dp := WalletActualPolePrices.unit_237093 (92782+524288*v)
  rw [show 7892904754+14693280768*(92782+524288*v)=1363279869121330+7703510787293184*v by ring] at dp
  have bp := WalletActualPolePrices.unit_1521168 (4+9*u)
  rw [show 301043708722+396718580736*(4+9*u)=1887918031666+3570467226624*u by ring] at bp
  have feeD := native (by omega) dp
  have feeB := native (by omega) bp
  have cash : 2^g*old (1363279869121330+7703510787293184*v)<old (1887918031666+3570467226624*u) := by
    rw [feeD,feeB,show 2^g*(K*(1363279869121330+7703510787293184*v))=K*(2^g*(1363279869121330+7703510787293184*v)) by ring]
    exact Nat.mul_lt_mul_of_pos_left gain (Nat.succ_pos _)
  refine ⟨v,cash,lo,hi,?_⟩
  intro h loc
  apply paid (j:=46+k+29) (D:=1363279869121330+7703510787293184*v) (by omega) (by omega) _ lo hi loc
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^g)).trans_lt cash
#print axioms original_1521168
theorem original_17829888 (g k : ℕ) (room : 42+2*g≤k) :
    ∃ a, a<3^k*3^26 ∧ ∀ t,∃ v,
      let u:=a+3^k*3^26*t
      2^g*old (1363279869121330+7703510787293184*v)<old (288356308613938+289207845356544*u) ∧
      shortcutStep^[51+k+29] (1363279869121330+7703510787293184*v)=288356308613938+289207845356544*u ∧
      shortcutStep^[51+k+29] (9*(1363279869121330+7703510787293184*v)-1)=9*(288356308613938+289207845356544*u)-1 ∧
      ∀ h,Row314CommonRank.parent h=288356308613938+289207845356544*u → Row314CommonRank.Paid old h := by
  obtain ⟨a,small,all⟩:=WalletPoleFullCylinder.cylinder valid_17829888 (by decide +kernel) g k room
  refine ⟨a,small,?_⟩
  intro t
  obtain ⟨v,gain,lo,hi⟩:=all t
  let u:=a+3^k*3^26*t
  change 2^g*(1363279869121330+7703510787293184*v)<288356308613938+289207845356544*u at gain
  have dp := WalletActualPolePrices.unit_237093 (92782+524288*v)
  rw [show 7892904754+14693280768*(92782+524288*v)=1363279869121330+7703510787293184*v by ring] at dp
  have bp := WalletActualPolePrices.unit_17829888 (242+243*u)
  rw [show 338618999602+1190155742208*(242+243*u)=288356308613938+289207845356544*u by ring] at bp
  have feeD := native (by omega) dp
  have feeB := native (by omega) bp
  have cash : 2^g*old (1363279869121330+7703510787293184*v)<old (288356308613938+289207845356544*u) := by
    rw [feeD,feeB,show 2^g*(K*(1363279869121330+7703510787293184*v))=K*(2^g*(1363279869121330+7703510787293184*v)) by ring]
    exact Nat.mul_lt_mul_of_pos_left gain (Nat.succ_pos _)
  refine ⟨v,cash,lo,hi,?_⟩
  intro h loc
  apply paid (j:=51+k+29) (D:=1363279869121330+7703510787293184*v) (by omega) (by omega) _ lo hi loc
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^g)).trans_lt cash
#print axioms original_17829888
theorem original_114241740 (g k : ℕ) (room : 47+2*g≤k) :
    ∃ a, a<3^k*3^26 ∧ ∀ t,∃ v,
      let u:=a+3^k*3^26*t
      2^g*old (1363279869121330+7703510787293184*v)<old (5321374875442+10711401679872*u) ∧
      shortcutStep^[49+k+29] (1363279869121330+7703510787293184*v)=5321374875442+10711401679872*u ∧
      shortcutStep^[49+k+29] (9*(1363279869121330+7703510787293184*v)-1)=9*(5321374875442+10711401679872*u)-1 ∧
      ∀ h,Row314CommonRank.parent h=5321374875442+10711401679872*u → Row314CommonRank.Paid old h := by
  obtain ⟨a,small,all⟩:=WalletPoleFullCylinder.cylinder valid_114241740 (by decide +kernel) g k room
  refine ⟨a,small,?_⟩
  intro t
  obtain ⟨v,gain,lo,hi⟩:=all t
  let u:=a+3^k*3^26*t
  change 2^g*(1363279869121330+7703510787293184*v)<5321374875442+10711401679872*u at gain
  have dp := WalletActualPolePrices.unit_237093 (92782+524288*v)
  rw [show 7892904754+14693280768*(92782+524288*v)=1363279869121330+7703510787293184*v by ring] at dp
  have bp := WalletActualPolePrices.unit_114241740 (4+9*u)
  rw [show 560751906610+1190155742208*(4+9*u)=5321374875442+10711401679872*u by ring] at bp
  have feeD := native (by omega) dp
  have feeB := native (by omega) bp
  have cash : 2^g*old (1363279869121330+7703510787293184*v)<old (5321374875442+10711401679872*u) := by
    rw [feeD,feeB,show 2^g*(K*(1363279869121330+7703510787293184*v))=K*(2^g*(1363279869121330+7703510787293184*v)) by ring]
    exact Nat.mul_lt_mul_of_pos_left gain (Nat.succ_pos _)
  refine ⟨v,cash,lo,hi,?_⟩
  intro h loc
  apply paid (j:=49+k+29) (D:=1363279869121330+7703510787293184*v) (by omega) (by omega) _ lo hi loc
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^g)).trans_lt cash
#print axioms original_114241740
theorem original_846641625 (g k : ℕ) (room : 43+2*g≤k) :
    ∃ a, a<3^k*3^26 ∧ ∀ t,∃ v,
      let u:=a+3^k*3^26*t
      2^g*old (1363279869121330+7703510787293184*v)<old (50151969865522+96402615118848*u) ∧
      shortcutStep^[50+k+29] (1363279869121330+7703510787293184*v)=50151969865522+96402615118848*u ∧
      shortcutStep^[50+k+29] (9*(1363279869121330+7703510787293184*v)-1)=9*(50151969865522+96402615118848*u)-1 ∧
      ∀ h,Row314CommonRank.parent h=50151969865522+96402615118848*u → Row314CommonRank.Paid old h := by
  obtain ⟨a,small,all⟩:=WalletPoleFullCylinder.cylinder valid_846641625 (by decide +kernel) g k room
  refine ⟨a,small,?_⟩
  intro t
  obtain ⟨v,gain,lo,hi⟩:=all t
  let u:=a+3^k*3^26*t
  change 2^g*(1363279869121330+7703510787293184*v)<50151969865522+96402615118848*u at gain
  have dp := WalletActualPolePrices.unit_237093 (92782+524288*v)
  rw [show 7892904754+14693280768*(92782+524288*v)=1363279869121330+7703510787293184*v by ring] at dp
  have bp := WalletActualPolePrices.unit_846641625 (4+9*u)
  rw [show 7306363146034+10711401679872*(4+9*u)=50151969865522+96402615118848*u by ring] at bp
  have feeD := native (by omega) dp
  have feeB := native (by omega) bp
  have cash : 2^g*old (1363279869121330+7703510787293184*v)<old (50151969865522+96402615118848*u) := by
    rw [feeD,feeB,show 2^g*(K*(1363279869121330+7703510787293184*v))=K*(2^g*(1363279869121330+7703510787293184*v)) by ring]
    exact Nat.mul_lt_mul_of_pos_left gain (Nat.succ_pos _)
  refine ⟨v,cash,lo,hi,?_⟩
  intro h loc
  apply paid (j:=50+k+29) (D:=1363279869121330+7703510787293184*v) (by omega) (by omega) _ lo hi loc
  exact (Nat.le_mul_of_pos_left _ (by positivity : 0<2^g)).trans_lt cash
#print axioms original_846641625
end CollatzConjecture.WalletPoleOriginalCylinders
