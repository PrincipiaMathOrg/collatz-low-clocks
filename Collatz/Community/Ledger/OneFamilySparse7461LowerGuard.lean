import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.TriplingBinarySurvivalRays
import Collatz.Community.Ledger.OneFamilySparseDeadCylinderSound
namespace CollatzConjecture.OneFamilySparse7461EarlierLower
open Function OneFamilyChainEndToEnd TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def buyer (w : ℕ) : ℕ := 17779919492458+20061226008576*w
def earlier (w : ℕ) : ℕ := 1875225883978+2115832430592*w
private def request : RequestRay := ⟨12799,6912,136522,73728⟩
private theorem registered : request ∈ paperRequests :=
  by
    rw [original_numeric_rows]
    apply List.mem_append_left
    decide +kernel

private theorem keep (n f x : ℕ) (bound : ∀ j ≤ f, n ≤ shortcutStep^[j] x) :
    drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have head := bound 0 (by omega)
    change n ≤ x at head
    simp [drops, Nat.not_lt_of_ge head]
  | succ f ih =>
    have head := bound 0 (by omega)
    change n ≤ x at head
    rw [drops, show decide (0<x ∧ x<n)=false by simp [Nat.not_lt_of_ge head], Bool.false_or]
    apply ih
    intro j hj
    exact bound (j+1) (by omega)

private theorem safe_initial (z i : ℕ) (hi : i ≤ 15) :
    (231959868896985901687302387967+914770766015284035973306908672*z) ≤ shortcutStep^[i] (231959868896985901687302387967+914770766015284035973306908672*z) := by
  interval_cases i
  · exact le_rfl
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 1 347939803345478852530953581951 1372156149022926053959960363008 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 2 521909705018218278796430372927 2058234223534389080939940544512 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 3 782864557527327418194645559391 3087351335301583621409910816768 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 4 1174296836290991127291968339087 4631027002952375432114866225152 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 5 1761445254436486690937952508631 6946540504428563148172299337728 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 6 2642167881654730036406928762947 10419810756642844722258449006592 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 7 3963251822482095054610393144421 15629716134964267083387673509888 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 8 5944877733723142581915589716632 23444574202446400625081510264832 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 9 2972438866861571290957794858316 11722287101223200312540755132416 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 10 1486219433430785645478897429158 5861143550611600156270377566208 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 11 743109716715392822739448714579 2930571775305800078135188783104 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 12 1114664575073089234109173071869 4395857662958700117202783174656 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 13 1671996862609633851163759607804 6593786494438050175804174761984 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 14 835998431304816925581879803902 3296893247219025087902087380992 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  · rw [row 231959868896985901687302387967 914770766015284035973306908672 15 417999215652408462790939901951 1648446623609512543951043690496 z (by decide +kernel) (by decide +kernel)]; exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))

private theorem buffer_from_bits (h n : ℕ) (bits : n < 2^((h+58)+1)) :
    2^1*n ≤ 3^(h+58)*3-1 := by
  have start : 2*n < 2*2^((h+58)+1) := Nat.mul_lt_mul_of_pos_left bits (by decide : 0 < (2 : ℕ))
  have a : 2*2^((h+58)+1) = 2^60*2^h := by rw [pow_succ,pow_add];ring
  have b : 2^60*2^h ≤ 2^60*3^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) h)
  have c : (2:ℕ)^60*3^h ≤ 3^59*3^h := Nat.mul_le_mul_right _ (by decide : (2:ℕ)^60 ≤ 3^59)
  have d : (3:ℕ)^59*3^h = 3^(h+58)*3 := by rw [pow_add];ring
  rw [a] at start
  have smaller := lt_of_lt_of_le start (b.trans c)
  rw [d] at smaller
  exact Nat.le_sub_one_of_lt smaller

theorem retained (z h : ℕ)
    (W : 6758435865730+7625597484987*(1169392512277340058+4611686018427387904*z)=2^(h+64)) :
    S (earlier (1169392512277340058+4611686018427387904*z)) := by
  let t := (33559008810327821424667589+132345307583229750574841856*z)
  have filing : parent request t = earlier (1169392512277340058+4611686018427387904*z) := by dsimp [parent,request,t,earlier];ring
  have sn : source request t = (231959868896985901687302387967+914770766015284035973306908672*z) := by dsimp [source,request,t];ring
  apply sparse_iff.mpr
  refine ⟨request,registered,t,by decide,filing,?_,?_⟩
  · clear W filing sn; simp [earlier, Nat.add_mod, Nat.mul_mod]
  rw [sn]
  apply keep
  have scaled : 4611686018427387904*(1933634806219+7625597484987*z) =
      4611686018427387904*(4*2^h) := by
    calc _ = 6758435865730+7625597484987*(1169392512277340058+4611686018427387904*z) := by ring
         _ = 2^(h+64) := W
         _ = _ := by rw [pow_add];ring
  have scale := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4611686018427387904) scaled
  clear W scaled filing sn
  have startEq : 417999215652408462790939901951+1648446623609512543951043690496*z+1=2^(h+58)*3 := by
    calc _ = 216172782113783808*(1933634806219+7625597484987*z) := by ring
         _ = _ := by rw [scale, pow_add];ring
  have crest : shortcutStep^[15] (231959868896985901687302387967+914770766015284035973306908672*z)=2^(h+58)*3-1 := by
    rw [row 231959868896985901687302387967 914770766015284035973306908672 15 417999215652408462790939901951 1648446623609512543951043690496 z (by decide +kernel) (by decide +kernel)]
    exact Nat.eq_sub_of_add_eq startEq
  have bits : (231959868896985901687302387967+914770766015284035973306908672*z) < 2^((h+58)+1) := by
    calc _ < 278666143768272308527293267968 + 1098964415739675029300695793664*z := by
                 exact Nat.add_lt_add_of_lt_of_le (by decide) (Nat.mul_le_mul_right _ (by decide))
         _ = 144115188075855872*(1933634806219+7625597484987*z) := by ring
         _ = _ := by rw [scale,pow_succ,pow_add]; ring
  have buffer := buffer_from_bits h _ bits
  exact TriplingBinarySurvivalRays.survives_crest (n:=(231959868896985901687302387967+914770766015284035973306908672*z)) (m:=15)
    (h:=h+58) (d:=1) (q:=3) (by decide) (safe_initial z) crest bits buffer


#print axioms retained
end CollatzConjecture.OneFamilySparse7461EarlierLower
