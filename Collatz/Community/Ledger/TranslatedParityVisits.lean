import Collatz.Community.Ledger.WholeParentRarePrefix
import Collatz.Community.Ledger.WholeParentPowerBlocks

namespace CollatzConjecture.TranslatedParityVisits
open Finset WholeParentRarePrefix WholeParentPowerBlocks

/-- A positive dyadic stride H times an odd slope u; the intercept c is arbitrary. -/
def visits (n N H u c : ℕ) := (range N).filter fun t =>
  429*n < shortcutOddCount (680*n) (u*(H*t)+c)

theorem blocks (n N c : ℕ) {H u : ℕ} (pos : 0<H) (odd : Odd u) :
    (visits n N H u c).card ≤ ((H*N)/2^(680*n)+1)*(rare n).card := by
  let M:=2^(680*n)
  let index (t : ℕ) := ((H*t)/M,(u*(H*t)+c)%M)
  have cop : Nat.Coprime M u :=
    Nat.Coprime.pow_left _ (Nat.Coprime.symm (Nat.coprime_two_right.mpr odd))
  have inj : Set.InjOn index (↑(visits n N H u c)) := by
    intro a ha b hb same
    have block : (H*a)/M=(H*b)/M := congrArg Prod.fst same
    have affine : u*(H*a)+c ≡ u*(H*b)+c [MOD M] := congrArg Prod.snd same
    have linear : u*(H*a) ≡ u*(H*b) [MOD M] := Nat.ModEq.add_right_cancel' c affine
    have rm : (H*a)%M=(H*b)%M := Nat.ModEq.cancel_left_of_coprime cop linear
    have e:=Nat.mod_add_div (H*a) M
    rw [rm,block,Nat.mod_add_div] at e
    exact Nat.eq_of_mul_eq_mul_left pos e.symm
  have subs : (visits n N H u c).card ≤ ((range ((H*N)/M+1)).product (rare n)).card := by
    apply card_le_card_of_injOn index _ inj
    intro t ht
    obtain ⟨inRange,bad⟩:=mem_filter.mp ht
    have lt:=mem_range.mp inRange
    have upper:=Nat.mul_le_mul_left H lt.le
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right upper)),?_⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩
    simpa [index,M,shortcutOddCount_mod_pow] using bad
  simpa [M] using subs

theorem visit_bound (n N c : ℕ) {H u : ℕ} (pos : 0<H) (odd : Odd u) :
    gain^n*(visits n N H u c).card ≤ H*N+2^(680*n) := by
  let M:=2^(680*n)
  have prod:=Nat.mul_le_mul_left ((H*N)/M+1) (rare_bound n)
  have size:=Nat.div_mul_le_self (H*N) M
  have cnt:=Nat.mul_le_mul_left (gain^n) (blocks n N c pos odd)
  change ((H*N)/M+1)*(gain^n*(rare n).card) ≤ ((H*N)/M+1)*M at prod
  change gain^n*(visits n N H u c).card ≤ gain^n*(((H*N)/M+1)*(rare n).card) at cnt
  change gain^n*(visits n N H u c).card ≤ H*N+M
  nlinarith only [prod,size,cnt]

/-- Optimizing at the actual interval length. -/
theorem raise {n N E K : ℕ} (price : gain^n*E ≤ K*N) (room : N ≤ period^(n+1)) :
    E^20 ≤ (K*gain)^20*N^19 := by
  have raised:=Nat.pow_le_pow_left price 20
  rw [mul_pow,mul_pow] at raised
  have fact : (gain^n)^20=period^n := by rw [←pow_mul,Nat.mul_comm n,pow_mul,gain_pow]
  have upper : N ≤ (gain^n)^20*gain^20 := by rw [fact,gain_pow];exact room.trans_eq (pow_succ ..)
  have bound := Nat.mul_le_mul_left (K^20*N^19) upper
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos 34) (n:=n)) (n:=20))
  change (gain^n)^20*E^20 ≤ (gain^n)^20*((K*gain)^20*N^19)
  calc
    _ ≤ _ := raised
    _ = (K^20*N^19)*N := by ring
    _ ≤ _ := bound
    _ = _ := by rw [mul_pow];ring

end CollatzConjecture.TranslatedParityVisits
