import Collatz.Community.Ledger.OriginalGate54First
import Collatz.Community.Ledger.OriginalGate54Balanced
namespace CollatzConjecture.OriginalGate54EveryGrade
open Finset OriginalGate54Balanced FundedPopulationStrip MixedParityMesh MixedParityEnergy
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private theorem last_digit {h m : ℕ} (hm : 2 ≤ m) (hh : h=1080*m-14) (r b : ℕ) :
    ∃ u, b ≤ u ∧ u < b+27 ∧ (r+2^h*u)%27=1 := by
  have exp : h=18*(60*m-1)+4 := by omega
  have modpow : 2^h%27=16 := by
    rw [exp,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have pick : ∀ s t : Fin 27, ∃ j : Fin 27,(s.val+16*(t.val+j.val))%27=1 := by decide +kernel
  obtain ⟨j,ok⟩:=pick ⟨r%27,by omega⟩ ⟨b%27,by omega⟩
  refine ⟨b+j.val,by omega,by have := j.isLt;omega,?_⟩
  simpa [Nat.add_mod,Nat.mul_mod,modpow] using ok

private theorem stable {h n : ℕ} (G : Good h n) (u k : ℕ) (le : k ≤ h+14) :
    |score k (n+2^h*u)| ≤ 16 := by
  by_cases small : k ≤ h
  · rw [periodic _ _ _ _ small]
    exact (G.1 k small).trans (by decide)
  have d:=distance h (k-h) (n+2^h*u)
  rw [Nat.add_sub_of_le (by omega),periodic h h n u (by omega)] at d
  have bd:=abs_le.mp G.2
  rw [abs_le] at d ⊢
  omega

private theorem avoids {v A c m : ℕ} (large : 2 ≤ m)
    (good : ∀ k ≤ E m, |score k (A*v-c)| ≤ 16) : v ∉ mesh A c (9*m) := by
  intro bad
  obtain ⟨j,hj,hit⟩:=mem_biUnion.mp bad
  have k:=Nat.mul_le_mul_right (9*m) (mem_range.mp hj)
  change (j+1)*(9*m) ≤ 120*(9*m) at k
  have when : (j+1)*(9*m) ≤ E m := by unfold E;omega
  have g:=abs_le.mp (good _ when)
  have lost:=(mem_filter.mp hit).2.2
  omega

theorem tile {m : ℕ} (hm : 2 ≤ m) (b : ℕ) :
    let d:=2^(E m-14)
    ∃ v, b*d≤v ∧ v≤(b+27)*d ∧ v%27=1 ∧
      v∉both (3^(lower m)*K) 1 (3^(upper m)*K) 10 (9*m) := by
  let h:=1080*m-14
  let A:=3^(lower m)*K
  let D:=3^(upper m)*K
  have oa : Odd A := (Odd.pow (by decide : Odd (3:ℕ))).mul (by decide : Odd K)
  have od : Odd D := (Odd.pow (by decide : Odd (3:ℕ))).mul (by decide : Odd K)
  have dpos : 10 ≤ D := by
    have l:=Nat.mul_le_mul_right K (Nat.one_le_pow (upper m) 3 (by decide))
    dsimp [D];unfold K at *;omega
  have apos : 1 ≤ A := by change 0 < 3^(lower m)*K; unfold K; positivity
  have eh : 2*(h/2)=h := by dsimp [h];omega
  obtain ⟨t,ht,gx,gy⟩:=balanced_prefix (h/2) (A-1) (D-10) A D oa od
  rw [eh] at ht gx gy
  obtain ⟨u,ul,uh,phase⟩:=last_digit hm (rfl : h=1080*m-14) (1+t) b
  let v:=1+t+2^h*u
  have size : 2^(cut (9*m))=2^h*16384 := by
    rw [show cut (9*m)=h+14 by unfold cut h;omega,pow_add]; rfl
  have positive:=Nat.two_pow_pos h
  have lower:=Nat.mul_le_mul_left (2^h) ul
  have upper:=Nat.mul_le_mul_left (2^h) (show u ≤ b+26 by omega)
  have arm {C c : ℕ} (ok : c ≤ C) (g : Good h (C-c+C*t)) :
      ∀ k ≤ E m, |score k (C*v-c)| ≤ 16 := by
    intro k hk
    have eq : C*v-c=C-c+C*t+2^h*(C*u) := by
      have e : C*v=C+C*t+2^h*(C*u) := by dsimp [v];ring
      omega
    rw [eq]
    apply stable g
    dsimp [h];unfold E at hk;omega
  refine ⟨v,?_,?_,phase,?_⟩
  · change b*2^h≤v
    rw [Nat.mul_comm];dsimp [v];omega
  · change v≤(b+27)*2^h
    rw [Nat.mul_comm, Nat.mul_add];rw [Nat.mul_add] at upper
    dsimp [v];omega
  · intro bad
    rcases mem_union.mp bad with l|r
    · exact avoids hm (arm apos gx) l
    · exact avoids hm (arm dpos gy) r

private theorem cap {m : ℕ} (hm : 2 ≤ m) : 2^(cut (9*m))=16384*2^(E m-14) := by
  rw [show cut (9*m)=14+(E m-14) by unfold cut E; omega, pow_add];rfl

theorem large {m : ℕ} (hm : 2 ≤ m) : (OriginalGate54Population.narrow m).Nonempty := by
  obtain ⟨v,lo,hi,phase,ok⟩:=tile hm 12288
  have pos:=Nat.two_pow_pos (E m-14)
  refine ⟨v,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_,phase⟩,ok⟩⟩ <;>
    rw [cap hm] <;> omega

theorem upper_band {m : ℕ} (hm : 2 ≤ m) : ∃ v, v∈FundedPopulationHorizon.good m ∧
    7*2^(E m)≤8*v := by
  obtain ⟨v,lo,hi,phase,ok⟩:=tile hm 14336
  have pos:=Nat.two_pow_pos (E m-14)
  have eq : cut (9*m)=E m := by unfold cut E;omega
  have sz := cap hm
  rw [eq] at sz
  refine ⟨v,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,?_,phase⟩,ok⟩,?_⟩ <;>
    simp only [eq,sz] <;> omega

theorem every {m : ℕ} (hm : 0 < m) : (OriginalGate54Population.narrow m).Nonempty := by
  rcases (show m=1 ∨ 2 ≤ m by omega) with rfl|many
  · exact ⟨_,OriginalGate54First.witness⟩
  · exact large many
#print axioms every
end CollatzConjecture.OriginalGate54EveryGrade
