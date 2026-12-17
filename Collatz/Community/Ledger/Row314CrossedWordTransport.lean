import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.OneFamilySparse15063Direct

namespace CollatzConjecture.Row314CrossedWordTransport

open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 8192

def Good (r a : ℕ) : Prop :=
  0 < r ∧ 0 < a ∧ 519*r ≤ 10*a ∧
  coeff r (2^26) 26 = (9*a-1,9*3^20) ∧
  coeff (9*r-1) (9*2^26) 26 = (a,3^20)

instance (r a : ℕ) : Decidable (Good r a) := by unfold Good; infer_instance

def letters : List (ℕ × ℕ) := [
  (699049,36320671),
  (1614815,83901248),
  (2443319,126947969),
  (2606975,135451025),
  (2975199,154582901),
  (4408319,229043690),
  (5327742,276814331),
  (5695966,295946207),
  (6064190,315078083),
  (6248303,324644021),
  (6616526,343775897),
  (7352975,382039649),
  (8703131,452189861),
  (9071355,471321737),
  (12285167,638302160),
  (12784283,664234820),
  (14073067,731196386),
  (14870887,772648784),
  (15147055,786997691),
  (16231271,843330437),
  (16427689,853535765),
  (16507439,857679344),
  (18263323,948910049),
  (19044093,989476712),
  (20404478,1060158365),
  (21437549,1113833906),
  (21764863,1130840018),
  (23125247,1201521671),
  (26408577,1372114232),
  (27237083,1415160953),
  (28587239,1485311165),
  (28894091,1501254395),
  (29303231,1522512035),
  (29671455,1541643911),
  (30581787,1588942160),
  (30663615,1593193688),
  (32392223,1683007217),
  (32668391,1697356124),
  (32760445,1702139093),
  (33128670,1721270969),
  (33865118,1759534721),
  (33957174,1764317690),
  (36350630,1888674884),
  (36841599,1914184052),
  (37282559,1937095064),
  (38147431,1982031353),
  (39562367,2055547358),
  (43019583,2235174416),
  (43203695,2244740354),
  (44820927,2328767081),
  (45041407,2340222587),
  (45740350,2376537722),
  (45924463,2386103660),
  (47673526,2476980071),
  (49115739,2551913252),
  (49668075,2580611066),
  (50133151,2604775024),
  (50465895,2622063464),
  (51219391,2661212951),
  (53196891,2763958211),
  (54639102,2838891392),
  (56234739,2921796188),
  (57359871,2980254698),
  (59456703,3089200103),
  (59824927,3108331979),
  (60118143,3123566621),
  (62095643,3226311881),
  (63456027,3296993534),
  (63665391,3307871467),
  (65861791,3421990118)]

theorem alphabet : letters.all (fun p => decide (Good p.1 p.2)) = true := by decide +kernel

def Arc (B D : ℕ) : Prop := ∃ p ∈ letters, ∃ j : ℕ, B=p.2+3^20*j ∧ D=p.1+2^26*j

inductive Chain : ℕ → ℕ → ℕ → Prop
  | stop (x : ℕ) : Chain 0 x x
  | prepend {n B D x : ℕ} : Arc B D → Chain n D x → Chain (n+1) B x

private theorem terms {p : ℕ × ℕ} (mem : p ∈ letters) : Good p.1 p.2 :=
  of_decide_eq_true (List.all_eq_true.mp alphabet p mem)

private theorem upper {a : ℕ} (pa : 0<a) (s j : ℕ) :
    9*(a+s*j)-1=(9*a-1)+(9*s)*j := by rw [Nat.mul_add,←Nat.mul_assoc]; omega

theorem ports {P : ℕ → Prop} (inv : ∀ i,P i ↔ P (shortcutStep i))
    {B D : ℕ} (arc : Arc B D) : (P D ↔ P (9*B-1)) ∧ (P (9*D-1) ↔ P B) := by
  obtain ⟨p,mem,j,rfl,rfl⟩ := arc
  obtain ⟨pr,pa,_,lo,hi⟩ := terms mem
  have l := row p.1 (2^26) 26 (9*p.2-1) (9*3^20) j (dvd_refl _) lo
  have u := row (9*p.1-1) (9*2^26) 26 p.2 (3^20) j (dvd_mul_left _ _) hi
  rw [upper pa,upper pr]
  exact ⟨move (h:=26) (j:=0) inv l,move (h:=26) (j:=0) inv u⟩

theorem contraction {B D : ℕ} (arc : Arc B D) : 0<D ∧ 519*D ≤ 10*B := by
  obtain ⟨p,mem,j,rfl,rfl⟩ := arc
  obtain ⟨pr,_,price,_,_⟩ := terms mem
  refine ⟨Nat.add_pos_left pr _,?_⟩
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.add_le_add price (Nat.mul_le_mul_right j (by decide : 519*2^26 ≤ 10*3^20))

theorem cumulative {n B x : ℕ} (path : Chain n B x) (pos : 0<B) :
    0<x ∧ 519^n*x ≤ 10^n*B := by
  induction path with
  | stop _ => simpa using pos
  | @prepend n B D x arc _ ih =>
    obtain ⟨pd,price⟩ := contraction arc
    obtain ⟨px,bound⟩ := ih pd
    refine ⟨px,?_⟩
    calc
      _ = 519*(519^n*x) := by rw [pow_succ]; ring
      _ ≤ 519*(10^n*D) := Nat.mul_le_mul_left _ bound
      _ = 10^n*(519*D) := by ring
      _ ≤ 10^n*(10*B) := Nat.mul_le_mul_left _ price
      _ = _ := by rw [pow_succ]; ring

theorem transport {P : ℕ → Prop} (inv : ∀ i,P i ↔ P (shortcutStep i))
    {n B x : ℕ} (path : Chain n B x) (funded : P x ↔ P (9*x-1)) : P B ↔ P (9*B-1) := by
  induction path with
  | stop => exact funded
  | prepend arc _ ih =>
    obtain ⟨left,right⟩ := ports inv arc
    exact right.symm.trans ((ih funded).symm.trans left)

theorem interval_buyer {P : ℕ → Prop} (inv : ∀ i,P i ↔ P (shortcutStep i))
    {K n B x : ℕ} (path : Chain n B x) (pos : 0<B)
    (width : 9*K*10^n ≤ 519^n)
    (buy : ∀ q, 0<q → K*q ≤ B → (P q ↔ P 1)) : P B ↔ P (9*B-1) := by
  obtain ⟨px,bound⟩ := cumulative path pos
  have cash : K*(9*x) ≤ B := by
    have scaled : 10^n*(K*(9*x)) ≤ 10^n*B := calc
        _ = (9*K*10^n)*x := by ring
        _ ≤ 519^n*x := Nat.mul_le_mul_right _ width
        _ ≤ _ := bound
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  have low := buy x px ((Nat.mul_le_mul_left K (by omega : x ≤ 9*x)).trans cash)
  have high := buy (9*x-1) (by omega) ((Nat.mul_le_mul_left K (Nat.sub_le _ _)).trans cash)
  exact transport inv path (low.trans high.symm)

theorem tariffs : 9*196609*10^4 ≤ 519^4 ∧ 9*2^2131*10^375 ≤ 519^375 := by decide +kernel

#print axioms ports
#print axioms interval_buyer
end CollatzConjecture.Row314CrossedWordTransport
