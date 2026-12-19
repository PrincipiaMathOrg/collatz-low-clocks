import Collatz.Community.Ledger.DeepTypedWords

namespace CollatzConjecture.ThirdTypedWords
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private fits sound small from Collatz.Community.Ledger.DeepTypedWords
open DeepTypedWords (cheap)
open EightGateMixedRow (source)
set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

def gain (q : ℕ) := if q%9=0 ∨ q%9=2 ∨ q%27=23 ∨ q%27=5 ∨ q%27=14 then 5120 else 1460

private def verify (aff : Form → Bool) (a s l r : ℕ) : Bool :=
  match follow aff (23+72*a,72*s) (TriplingProfile214.unpack 1000 l),
        follow aff (155+486*a,486*s) (TriplingProfile214.unpack 1000 r) with
  | some x,some y => decide (x=y)
  | _,_ => false

private theorem branch {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (aff : Form→Bool) (a s l r k : ℕ) (checked : verify aff a s l r=true)
    (buy : ∀ f : Form,0<value f k → value f k%9=1 → aff f=true →
      (P (value f k) ↔ P (9*value f k-1))) :
    let n:=46+144*(a+s*k)
    P n ↔ P (9*n-1) := by
  let lo : Form := (23+72*a,72*s)
  let hi : Form := (155+486*a,486*s)
  let lw:=TriplingProfile214.unpack 1000 l
  let rwrd:=TriplingProfile214.unpack 1000 r
  change (match follow aff lo lw,follow aff hi rwrd with
      | some u,some v => decide (u=v)
      | _,_ => false)=true at checked
  cases a1 : follow aff lo lw with
  | none => simp [a1] at checked
  | some f =>
    cases a2 : follow aff hi rwrd with
    | none => simp [a2] at checked
    | some g =>
      simp only [a1,a2,decide_eq_true_eq] at checked
      subst g
      have same:=(walk_label inv buy lw lo f a1).trans (walk_label inv buy rwrd hi f a2).symm
      apply (TriplingProfile213No225.target_iff inv (a+s*k)).mpr
      convert same using 2 <;> unfold value <;> dsimp [lo,hi] <;> ring

private def sub (h m : ℕ) : Form := (12718+147456*h,147456*m)
private def mainAff (h m M : ℕ) (extra : Bool) (f : Form) : Bool :=
  fits (source h) (3456*m) M f || (extra && decide (f=sub h m))
private def test (h m M l r u v : ℕ) (extra : Bool) : Bool :=
  verify (mainAff h m M extra) (353+4096*h) (4096*m) l r &&
  (!extra || verify (fits (source h) (3456*m) M) (88+1024*h) (1024*m) u v)

private theorem cell {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h m M l r u v k : ℕ) (extra : Bool) (checked : test h m M l r u v extra=true)
    (pay : ∀ n,cheap (source (h+m*k)) M n → (P n ↔ P (9*n-1))) :
    let q:=h+m*k
    P (50878+589824*q) ↔ P (9*(50878+589824*q)-1) := by
  obtain ⟨one,two⟩:=Bool.and_eq_true_iff.mp checked
  have src : source (h+m*k)=source h+3456*m*k := by unfold source;ring
  have direct (f : Form) (ok : fits (source h) (3456*m) M f=true) :
      P (value f k) ↔ P (9*value f k-1) := by
    apply pay;rw [src];exact sound ok k
  have use_gate (f : Form) (_ : 0<value f k) (_ : value f k%9=1) (ok : mainAff h m M extra f=true) :
      P (value f k) ↔ P (9*value f k-1) := by
    rcases Bool.or_eq_true_iff.mp ok with small|nested
    · exact direct f small
    obtain ⟨enabled,ident⟩:=Bool.and_eq_true_iff.mp nested
    have e:=of_decide_eq_true ident
    rw [e]
    have inner : verify (fits (source h) (3456*m) M) (88+1024*h) (1024*m) u v=true := by
      simpa [enabled] using two
    have paths:=branch inv _ _ _ _ _ k inner (fun f _ _ ok=>direct f ok)
    have val : value (sub h m) k=46+144*((88+1024*h)+(1024*m)*k) := by unfold value sub;dsimp;ring
    rw [val];exact paths
  have paths:=branch inv _ _ _ _ _ k one use_gate
  have val : 50878+589824*(h+m*k)=46+144*((353+4096*h)+(4096*m)*k) := by ring
  dsimp only;rw [val];exact paths

private theorem heavy {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (pay : ∀ n,cheap (source q) (gain q) n → (P n ↔ P (9*n-1))) :
    P (50878+589824*q) ↔ P (9*(50878+589824*q)-1) := by
  by_cases hit0 : q%27=0
  · have eq : q=0+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 0 27 5120 0x2bec70d97aa8f36 0xa3b5c2f6a38c658cdb0a 0 0 (q/27) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit1 : q%3=1
  · have eq : q=1+3*(q/3) := by omega
    have factor : gain q=1460 := by unfold gain;split <;> omega
    have hyp:=cell inv 1 3 1460 0xd1aff167d5093a922b6b785b47fafaa290cada4f 0x13694ee2bdf68cbc2f0ac46fab1b87240296e51 0 0 (q/3) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit2 : q%9=2
  · have eq : q=2+9*(q/9) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 2 9 5120 0x806beb4438889ba7d7b4567bb9caa1a4 0x1c8650c27c0d60ce939d51c 0 0 (q/9) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit3 : q%9=3
  · have eq : q=3+9*(q/9) := by omega
    have factor : gain q=1460 := by unfold gain;split <;> omega
    have hyp:=cell inv 3 9 1460 0x32713f055d3051dcbb6782bce88d20d44d1724a 0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600 0 0 (q/9) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit4 : q%27=5
  · have eq : q=5+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 5 27 5120 0x16e3b607de8d794966b3af2925124 0x528575719f247ff94 0x1a761463e1 0x2e38cadd70856bc0830056 (q/27) true (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit5 : q%9=6
  · have eq : q=6+9*(q/9) := by omega
    have factor : gain q=1460 := by unfold gain;split <;> omega
    have hyp:=cell inv 6 9 1460 0x1a96c114f228d3b6171f0236d212e6ecfd749f529f 0x91c7e6de6bdf881 0 0 (q/9) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit6 : q%27=8
  · have eq : q=8+27*(q/27) := by omega
    have factor : gain q=1460 := by unfold gain;split <;> omega
    have hyp:=cell inv 8 27 1460 0xfa6cc6a4139eba454a4591a2465977 0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6 0x864e89fda4883277b 0x1188192ec3009f0db06ea64d4 (q/27) true (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit7 : q%27=9
  · have eq : q=9+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 9 27 5120 0xc50912fb76b5f45aa9a60beb14629f3be4d 0x545ad9916f 0 0 (q/27) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit8 : q%27=14
  · have eq : q=14+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 14 27 5120 0x2695dd778fb7c08f1755ff1e98cec46d 0xb16c14e2a7bdcef40fef86c7344b051108ad0d253db 0x1a761463e1 0x2e38cadd70856bc0830056 (q/27) true (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit9 : q%81=17
  · have eq : q=17+81*(q/81) := by omega
    have factor : gain q=1460 := by unfold gain;split <;> omega
    have hyp:=cell inv 17 81 1460 0xfa6cc6a4139eba454a4591a2465977 0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6 0x312853c2ae8b80bc6d76282a117 0x8d533ebeae2c43033ac849b0f538ab465f8efcd2b4afc45151d94ce98f36d6e0f642389c462e9431a64a3d71 (q/81) true (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit10 : q%27=18
  · have eq : q=18+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 18 27 5120 0x2ea041bf000de06de2fb59ab2c1ba4c1994d8bd7ded307a1afbab 0x1ead19a9ca8c2506135d5ce7 0 0 (q/27) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit11 : q%27=23
  · have eq : q=23+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 23 27 5120 0x34b341abda1d42e645e4f 0x644eb9a07282aa827edcd 0 0 (q/27) false (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit12 : q%27=26
  · have eq : q=26+27*(q/27) := by omega
    have factor : gain q=1460 := by unfold gain;split <;> omega
    have hyp:=cell inv 26 27 1460 0xfa6cc6a4139eba454a4591a2465977 0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6 0xa02dc669e39b60a36b22b100f9b62bec91babb3133bbcc51165e 0x332ed5674f4025168acaa01efb0cfd40c455ddd (q/27) true (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit13 : q%81=44
  · have eq : q=44+81*(q/81) := by omega
    have factor : gain q=1460 := by unfold gain;split <;> omega
    have hyp:=cell inv 44 81 1460 0xfa6cc6a4139eba454a4591a2465977 0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6 0xc99f15c917a3e067006bbac7a7f2fb49a27f57b425fd7169a45981e 0x1916e7a2e40964656c1bef2b23daf993ada98a63843d0f53fb1441595766874fdd01e6558e2ca2b2eb66034ae952 (q/81) true (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  have hit14 : q%81=71 := by omega
  have eq : q=71+81*(q/81) := by omega
  have factor : gain q=1460 := by unfold gain;split <;> omega
  have hyp:=cell inv 71 81 1460 0xfa6cc6a4139eba454a4591a2465977 0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6 0xa198cdebc5367c21de8c34768fbe6 0x7b2160891e75f28a44548392a4d09864ba465bdd60 (q/81) true (by decide +kernel)
  rw [←eq,←factor] at hyp
  exact hyp pay
theorem cover {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (q : ℕ)
    (pay : ∀ n, cheap (source q) (gain q) n → (P n ↔ P (9*n-1))) :
    P (source q) ↔ P (9*source q-1) := by
  apply EightGateMixedRow.cover inv q
  intro f mem
  have either : ∀ f∈EightGateMixedRow.gates, f∈small ∨ f=(50878,589824) := by decide +kernel
  rcases either f mem with light|rfl
  · have all : ∀ f∈small, fits 298 3456 5120 f=true := by decide +kernel
    have state:=sound (all f light) q
    apply pay
    obtain ⟨pos,phase,row,bound⟩:=state
    refine ⟨pos,phase,row,?_⟩
    have g : gain q≤5120 := by unfold gain;split <;> decide
    have le:=Nat.mul_le_mul_right (value f q) (Nat.mul_le_mul_right (DeepTypedWords.units (value f q%576)) g)
    exact le.trans_lt bound
  · exact heavy inv q pay

#print axioms cover
end CollatzConjecture.ThirdTypedWords
