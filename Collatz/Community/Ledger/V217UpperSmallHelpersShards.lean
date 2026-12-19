import Mathlib
import Collatz.Community.Ledger.V217UpperSmallHelpers

/-!
# v = 217 shards: no buyer-capped affine helper touches the upper component

Part lean-e3e7d7468dd1 (from n-7a2fb75fd5 and V217UpperSmallHelpers). For each shard r in
{4, 5, 7, 8, 9, 13} mod 16, with buyer `A_r + S' w` (`A_r = 1061111159576370514 + 1247968747541495808 r`,
`S' = 16 * 1247968747541495808`) and its exact upper component (11 labels; 12 at r = 7 and r = 9, where
the local row (82,5,213088728) is added), we prove for `0 < a < A_r` and `2^e 3^j ≤ S'`:
`norm (a, 2^e 3^j) e ∉ labels` and `norm (9a - 1, 9 * 2^e 3^j) e ∉ labels`.

The reverse lists `level`, the step `step`, and `mem_level` are reused from V217UpperSmallHelpers;
here the per-state test is parametric in the buyer, and the pruning bound is L = 66.
-/

namespace CollatzConjecture.V217UpperSmallHelpersShards
open RayComponentCore (Label advance norm)
open V217UpperSmallHelpers (step level mem_level)

/-- Per-state test, parametric in the buyer `(A, S)`. -/
def ok' (A S n : ℕ) (s : ℕ × ℕ) : Bool :=
  !(decide (0 < s.1) && decide (s.1 < A) && decide (2 ^ n * 3 ^ s.2 ≤ S)) &&
  !(decide (2 ≤ s.2) && decide (s.1 % 9 = 8) && decide ((s.1 + 1) / 9 < A) &&
    decide (2 ^ n * 3 ^ (s.2 - 2) ≤ S))

def scan' (A S L : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => true
  | f + 1, n, lv => lv.all (ok' A S n) && scan' A S L f (n + 1) (lv.flatMap (step L n))

theorem scan'_spec (A S L x k : ℕ) : ∀ (f n : ℕ), scan' A S L f n (level L x k n) = true →
    ∀ m, m < f → ∀ s ∈ level L x k (n + m), ok' A S (n + m) s = true
  | 0, n, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | f + 1, n, h, m, hm => by
    have h' : ((level L x k n).all (ok' A S n) &&
        scan' A S L f (n + 1) ((level L x k n).flatMap (step L n))) = true := h
    rw [Bool.and_eq_true] at h'
    rcases m with _ | m
    · intro s hs
      exact List.all_eq_true.mp h'.1 s hs
    · intro s hs
      have := scan'_spec A S L x k f (n + 1) h'.2 m (by omega)
      rw [show n + 1 + m = n + (m + 1) by omega] at this
      exact this s hs

theorem small' {S e j : ℕ} (hS : S < 2 ^ 65) (hs : 2 ^ e * 3 ^ j ≤ S) : e + j ≤ 64 := by
  have h1 : 2 ^ (e + j) ≤ 2 ^ e * 3 ^ j := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) j)
  by_contra hc
  have h2 : 2 ^ 65 ≤ 2 ^ (e + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (lt_irrefl S) (lt_of_lt_of_le hS (h2.trans (h1.trans hs)))

theorem okAt' (A S : ℕ) (U : List (ℕ × ℕ))
    (hc : ∀ p ∈ U, scan' A S 66 65 0 (level 66 p.1 p.2 0) = true)
    {p : ℕ × ℕ} (hp : p ∈ U) {n : ℕ} (hn : n ≤ 64) {s : ℕ × ℕ}
    (hs : s ∈ level 66 p.1 p.2 n) : ok' A S n s = true := by
  have := scan'_spec A S 66 p.1 p.2 65 0 (hc p hp) n (by omega)
  rw [Nat.zero_add] at this
  exact this s hs

theorem lower_gen (A S : ℕ) (U : List (ℕ × ℕ))
    (hc : ∀ p ∈ U, scan' A S 66 65 0 (level 66 p.1 p.2 0) = true) (hS : S < 2 ^ 65)
    (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ U.map (fun p => ((p.1, 3 ^ p.2) : Label)) := by
  intro hm
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
  have hej := small' hS hs
  have mem := mem_level 66 p.1 p.2 e a j (by omega) hpe.symm
  have := okAt' A S U hc hp (by omega) mem
  unfold ok' at this
  simp [ha, hA, hs] at this

theorem upper_gen (A S : ℕ) (U : List (ℕ × ℕ))
    (hc : ∀ p ∈ U, scan' A S 66 65 0 (level 66 p.1 p.2 0) = true) (hS : S < 2 ^ 65)
    (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ U.map (fun p => ((p.1, 3 ^ p.2) : Label)) := by
  intro hm
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
  rw [show 9 * (2 ^ e * 3 ^ j) = 2 ^ e * 3 ^ (j + 2) by ring] at hpe
  have hej := small' hS hs
  have mem := mem_level 66 p.1 p.2 e (9 * a - 1) (j + 2) (by omega) hpe.symm
  have := okAt' A S U hc hp (by omega) mem
  have h1 : (9 * a - 1) % 9 = 8 := by omega
  have h2 : (9 * a - 1 + 1) / 9 = a := by omega
  unfold ok' at this
  simp [h1, h2, hA, hs] at this

/-! ## Shard r = 4 (mod 16) -/
namespace R4
def A : ℕ := 6052986149742353746
def S : ℕ := 19967499960663932928
def U : List (ℕ × ℕ) :=
  [(895576007511630446849, 45),
   (2686728022534891340489, 46),
   (72541656608442066193481, 49),
   (217624969825326198576281, 50),
   (217624969825326198580619, 50),
   (217624969825326198582851, 50),
   (652874909475978595750766, 51),
   (1958624728427935787205541, 52),
   (5875874185283807361750940, 53),
   (1427837427023965188893440919, 58),
   (38551610529647060099748979751, 61)]
def labels : List Label := U.map fun p => (p.1, 3 ^ p.2)
def check : Bool := U.all fun p => scan' A S 66 65 0 (level 66 p.1 p.2 0)
theorem check_ok : check = true := by
  decide +kernel
theorem S_lt : S < 2 ^ 65 := by unfold S; norm_num

theorem lower_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ labels :=
  lower_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs

theorem upper_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ labels :=
  upper_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs
end R4

/-! ## Shard r = 5 (mod 16) -/
namespace R5
def A : ℕ := 7300954897283849554
def S : ℕ := 19967499960663932928
def U : List (ℕ × ℕ) :=
  [(1080220551671057552995, 45),
   (1080220551671057553013, 45),
   (29165954895118553930954, 48),
   (87497864685355661791474, 49),
   (262493594056066985380991, 50),
   (787480782168200956136279, 51),
   (7087327039513808605300735, 53),
   (21261981118541425815499253, 54),
   (21261981118541425815920069, 54),
   (191357830066872832341782350, 56),
   (15499984235416699419559728659, 60)]
def labels : List Label := U.map fun p => (p.1, 3 ^ p.2)
def check : Bool := U.all fun p => scan' A S 66 65 0 (level 66 p.1 p.2 0)
theorem check_ok : check = true := by
  decide +kernel
theorem S_lt : S < 2 ^ 65 := by unfold S; norm_num

theorem lower_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ labels :=
  lower_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs

theorem upper_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ labels :=
  upper_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs
end R5

/-! ## Shard r = 7 (mod 16) -/
namespace R7
def A : ℕ := 9796892392366841170
def S : ℕ := 19967499960663932928
def U : List (ℕ × ℕ) :=
  [(1449509639989911765326, 45),
   (1449509639989911765344, 45),
   (117410280839182852990235, 49),
   (117410280839182852992424, 49),
   (352230842517548558974865, 50),
   (1056692527552645676925122, 51),
   (3170077582657937030755336, 52),
   (9510232747973811092299034, 53),
   (9510232747973811092406280, 53),
   (85592094731764299831602929, 55),
   (256776284195292899493471290, 56),
   (6932959673272908286282177603, 59)]
def labels : List Label := U.map fun p => (p.1, 3 ^ p.2)
def check : Bool := U.all fun p => scan' A S 66 65 0 (level 66 p.1 p.2 0)
theorem check_ok : check = true := by
  decide +kernel
theorem S_lt : S < 2 ^ 65 := by unfold S; norm_num

theorem lower_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ labels :=
  lower_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs

theorem upper_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ labels :=
  upper_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs
end R7

/-! ## Shard r = 8 (mod 16) -/
namespace R8
def A : ℕ := 11044861139908336978
def S : ℕ := 19967499960663932928
def U : List (ℕ × ℕ) :=
  [(544718061383112957170, 44),
   (4902462552448016614471, 46),
   (397099466748289345768843, 50),
   (397099466748289345773005, 50),
   (397099466748289345775413, 50),
   (1191298400244868037312867, 51),
   (1191298400244868037319544, 51),
   (10721685602203812335950121, 53),
   (10721685602203812335956076, 53),
   (289485511259502933069315760, 56),
   (23448326412019737578489934884, 60)]
def labels : List Label := U.map fun p => (p.1, 3 ^ p.2)
def check : Bool := U.all fun p => scan' A S 66 65 0 (level 66 p.1 p.2 0)
theorem check_ok : check = true := by
  decide +kernel
theorem S_lt : S < 2 ^ 65 := by unfold S; norm_num

theorem lower_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ labels :=
  lower_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs

theorem upper_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ labels :=
  upper_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs
end R8

/-! ## Shard r = 9 (mod 16) -/
namespace R9
def A : ℕ := 12292829887449832786
def S : ℕ := 19967499960663932928
def U : List (ℕ × ℕ) :=
  [(1818798728308765977656, 45),
   (1818798728308765977674, 45),
   (49107565664336681396794, 48),
   (147322696993010044188995, 49),
   (1325904272937090397720660, 51),
   (3977712818811271193121866, 52),
   (3977712818811271193141897, 52),
   (11933138456433813579398624, 53),
   (35799415369301440738517611, 54),
   (107398246107904322215053410, 55),
   (107398246107904322215499243, 55),
   (26097773804220750298133336959, 60)]
def labels : List Label := U.map fun p => (p.1, 3 ^ p.2)
def check : Bool := U.all fun p => scan' A S 66 65 0 (level 66 p.1 p.2 0)
theorem check_ok : check = true := by
  decide +kernel
theorem S_lt : S < 2 ^ 65 := by unfold S; norm_num

theorem lower_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ labels :=
  lower_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs

theorem upper_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ labels :=
  upper_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs
end R9

/-! ## Shard r = 13 (mod 16) -/
namespace R13
def A : ℕ := 17284704877615816018
def S : ℕ := 19967499960663932928
def U : List (ℕ × ℕ) :=
  [(7672130714839423206950, 46),
   (7672130714839423207004, 46),
   (23016392144518269620878, 47),
   (621442587901993279759547, 50),
   (621442587901993279763884, 50),
   (1864327763705979839298347, 51),
   (16778949873353818553564779, 53),
   (16778949873353818553705051, 53),
   (50336849620061455661097290, 54),
   (1359094939741659302845614332, 57),
   (12231854457674933725568981753, 59)]
def labels : List Label := U.map fun p => (p.1, 3 ^ p.2)
def check : Bool := U.all fun p => scan' A S 66 65 0 (level 66 p.1 p.2 0)
theorem check_ok : check = true := by
  decide +kernel
theorem S_lt : S < 2 ^ 65 := by unfold S; norm_num

theorem lower_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (a, 2 ^ e * 3 ^ j) e ∉ labels :=
  lower_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs

theorem upper_not_mem (a e j : ℕ) (ha : 0 < a) (hA : a < A) (hs : 2 ^ e * 3 ^ j ≤ S) :
    norm (9 * a - 1, 9 * (2 ^ e * 3 ^ j)) e ∉ labels :=
  upper_gen A S U (fun p hp => List.all_eq_true.mp check_ok p hp) S_lt a e j ha hA hs
end R13

end CollatzConjecture.V217UpperSmallHelpersShards
