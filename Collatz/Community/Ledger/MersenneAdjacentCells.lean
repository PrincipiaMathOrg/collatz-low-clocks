import Collatz.Community.Ledger.MersenneFiveWords
namespace CollatzConjecture.MersenneAdjacentCells
open Function Finset MixedNamedEvenHelper MersenneFiveWords
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private follow ok lab from Collatz.Community.Ledger.MersenneFiveWords
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

structure Cell where
  phase : ℕ
  period : ℕ
  intercept : ℕ
  clock : ℕ

def cells : List Cell := [⟨16,32,23,8⟩, ⟨56,64,15,9⟩, ⟨108,128,59,10⟩, ⟨40,128,95,10⟩, ⟨134,256,33,11⟩, ⟨200,256,63,11⟩, ⟨76,256,219,11⟩, ⟨70,512,97,12⟩, ⟨316,512,363,12⟩, ⟨136,512,383,12⟩, ⟨140,512,411,12⟩]

private def valid (v : Cell) : Bool := decide (
    1<8*v.period ∧ v.period∣512 ∧ 1+8*v.intercept<8*v.period ∧
    Nat.powMod 3 (766+54*v.phase) (8*v.period)=1+8*v.intercept ∧
    Nat.powMod 3 (54*v.period) (8*v.period)=1 ∧
    ok (8*v.intercept,8*v.period) (2+24*v.intercept,24*v.period) v.clock v.clock=true)

private theorem all_valid : cells.all valid=true := by decide +kernel

def accepts (s : ℕ) := cells.any (fun v=>s%v.period==v.phase)

def book := (range 512).filter fun s=> accepts s=true

theorem count : book.card=42 := by decide +kernel

private theorem powphase (s : ℕ) (v : Cell) (h : valid v=true) (idx : s%v.period=v.phase) :
    (3:ℕ)^(766+54*s)%(8*v.period)=1+8*v.intercept := by
  obtain ⟨large,_,less,base,step,_⟩:=of_decide_eq_true h
  have low : 3^(766+54*v.phase) ≡ 1+8*v.intercept [MOD 8*v.period] := by
    change 3^(766+54*v.phase)%(8*v.period)=(1+8*v.intercept)%(8*v.period)
    rw [Nat.mod_eq_of_lt less,←Nat.powMod_def,base]
  have period : (3:ℕ)^(54*v.period) ≡ 1 [MOD 8*v.period] := by
    change 3^(54*v.period)%(8*v.period)=1%(8*v.period)
    rw [Nat.mod_eq_of_lt large,←Nat.powMod_def,step]
  let t:=s/v.period
  have fort:=Nat.mod_add_div s v.period
  rw [idx] at fort
  have eqn : 766+54*s=766+54*v.phase+(54*v.period)*t := by
    dsimp [t];rw [Nat.mul_assoc];omega
  have out : (3:ℕ)^(766+54*s) ≡ 1+8*v.intercept [MOD 8*v.period] := by
    rw [eqn,pow_add,pow_mul];simpa using low.mul (period.pow t)
  change _=(1+8*v.intercept)%(8*v.period) at out
  rwa [Nat.mod_eq_of_lt less] at out

private theorem to_three {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2^n-1) ↔ P (3^n-1) := by
  have eqn:=run n 1 (by decide)
  simp only [Nat.mul_one] at eqn
  rw [←eqn];exact lab inv n _

theorem closes {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ) (hit : s%512∈book) :
    P (2^(a (9*s)-4)-1) ↔ P (2^(a (9*s)-3)-1) := by
  have found:=(mem_filter.mp hit).2
  obtain ⟨v,mem,found⟩:=List.any_eq_true.mp found
  have hv:=List.all_eq_true.mp all_valid v mem
  obtain ⟨_,div,_,_,_,trial⟩:=of_decide_eq_true hv
  have phase : (s%512)%v.period=v.phase := of_decide_eq_true (by simpa using found)
  rw [Nat.mod_mod_of_dvd _ div] at phase
  have hn:=powphase s v hv phase
  let n:=a (9*s)-4
  have exp : n=766+54*s := by unfold n a;omega
  rw [←exp] at hn
  let k:=3^n/(8*v.period)
  have addr:=Nat.mod_add_div (3^n) (8*v.period)
  rw [hn] at addr
  have x : 3^n-1=MersenneFiveWords.val k (8*v.intercept,8*v.period) := by dsimp only [MersenneFiveWords.val,k];omega
  have y : 3^(n+1)-1=MersenneFiveWords.val k (2+24*v.intercept,24*v.period) := by
    rw [pow_succ];dsimp only [MersenneFiveWords.val,k]
    rw [show 24*v.period=3*(8*v.period) by omega,Nat.mul_assoc];omega
  have path:=follow inv k _ _ _ _ trial
  rw [←x,←y] at path
  have up : a (9*s)-3=n+1 := by unfold n a;omega
  rw [up];exact (to_three inv n).trans (path.trans (to_three inv (n+1)).symm)

#print axioms count
#print axioms closes
end CollatzConjecture.MersenneAdjacentCells
