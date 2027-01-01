import Collatz.Community.Ledger.EightGateMixedRow
import Collatz.Community.Ledger.TriplingProfile213No225

namespace CollatzConjecture.DeepTypedWords
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open EightGateMixedRow (source)
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def fifth : ℕ := 24583*2308*3073*3641^2
def units (r : ℕ) : ℕ :=
  if r%144=46 then 2308*3073*3641^2 else if r%288=118 then 3073*3641^2
  else if r%576=568 then 3641^2 else if r%576=460 then 3641 else 1
def allowed (r : ℕ) : Prop := r%144=46 ∨ r%288=118 ∨ r%576=568 ∨ r%576=460 ∨
  r%288=244 ∨ r%144=91 ∨ r%288=82
instance (r : ℕ) : Decidable (allowed r) := by unfold allowed;infer_instance

def gain (q : ℕ) := if q%9=0 ∨ q%9=2 ∨ q%27=23 then 5120 else 576
def cheap (D M n : ℕ) : Prop := 0<n ∧ n%9=1 ∧ allowed (n%576) ∧
  M*units (n%576)*n<fifth*D

private def fits (D S M : ℕ) (f : Form) : Bool :=
  decide (0<f.1 ∧ f.1%9=1 ∧ f.2%576=0 ∧ allowed (f.1%576) ∧
    M*units (f.1%576)*f.1<fifth*D ∧ M*units (f.1%576)*f.2≤ fifth*S)

private theorem sound {D S M : ℕ} {f : Form} (ok : fits D S M f=true) (k : ℕ) :
    cheap (D+S*k) M (value f k) := by
  obtain ⟨pos,one,phase,row,fee,sl⟩:=of_decide_eq_true ok
  let u:=units (f.1%576)
  have phased : value f k%576=f.1%576 := by
    unfold value;rw [Nat.add_mod,Nat.mul_mod,phase,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  have z:=Nat.mul_le_mul_right k sl
  have price : M*u*(value f k)<fifth*(D+S*k) := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le fee z
  refine ⟨by unfold value;omega,by omega,phased ▸ row,?_⟩
  rw [phased];exact price

private def test (h m M l r : ℕ) : Bool :=
  let a:=353+4096*h
  let s:=4096*m
  let afford:=fits (source h) (3456*m) M
  match follow afford (23+72*a,72*s) (TriplingProfile214.unpack 1000 l),
        follow afford (155+486*a,486*s) (TriplingProfile214.unpack 1000 r) with
  | some x,some y => decide (x=y)
  | _,_ => false

private theorem cell {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h m M l r k : ℕ) (tested : test h m M l r=true)
    (pay : ∀ n, cheap (source (h+m*k)) M n → (P n ↔ P (9*n-1))) :
    let q:=h+m*k
    P (50878+589824*q) ↔ P (9*(50878+589824*q)-1) := by
  let a:=353+4096*h
  let s:=4096*m
  let aff:=fits (source h) (3456*m) M
  let lo : Form := (23+72*a,72*s)
  let hi : Form := (155+486*a,486*s)
  let lw:=TriplingProfile214.unpack 1000 l
  let rwrd:=TriplingProfile214.unpack 1000 r
  have src : source (h+m*k)=source h+3456*m*k := by unfold source;ring
  have buy : ∀ f : Form,0<value f k → value f k%9=1 → aff f=true →
      (P (value f k) ↔ P (9*value f k-1)) := by
    intro f _ _ ok;apply pay;rw [src];exact sound ok k
  change (match follow aff lo lw,follow aff hi rwrd with
      | some u,some v => decide (u=v)
      | _,_ => false)=true at tested
  cases a1 : follow aff lo lw with
  | none => simp [a1] at tested
  | some f =>
    cases a2 : follow aff hi rwrd with
    | none => simp [a2] at tested
    | some g =>
      simp only [a1,a2,decide_eq_true_eq] at tested
      subst g
      have eq:=(walk_label inv buy lw lo f a1).trans (walk_label inv buy rwrd hi f a2).symm
      have z : 50878+589824*(h+m*k)=46+144*(a+s*k) := by dsimp [a,s];ring
      dsimp only
      rw [z]
      apply (TriplingProfile213No225.target_iff inv (a+s*k)).mpr
      convert eq using 2 <;> unfold value <;> dsimp [lo,hi] <;> ring

private theorem heavy {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ)
    (pay : ∀ n, cheap (source q) (gain q) n → (P n ↔ P (9*n-1))) :
    P (50878+589824*q) ↔ P (9*(50878+589824*q)-1) := by
  by_cases hit0 : q%9=8
  · have eq : q=8+9*(q/9) := by omega
    have factor : gain q=576 := by unfold gain;split <;> omega
    have hyp:=cell inv 8 9 576 0xfa6cc6a4139eba454a4591a2465977 0x2717b66ab4c49594fde8d8faccb3dbeb62f847cde51e514f6 (q/9) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit1 : q%9=2
  · have eq : q=2+9*(q/9) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 2 9 5120 0x806beb4438889ba7d7b4567bb9caa1a4 0x1c8650c27c0d60ce939d51c (q/9) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit2 : q%27=5
  · have eq : q=5+27*(q/27) := by omega
    have factor : gain q=576 := by unfold gain;split <;> omega
    have hyp:=cell inv 5 27 576 0x16e3b607de8d794966b3af2925124 0x528575719f247ff94 (q/27) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit3 : q%27=14
  · have eq : q=14+27*(q/27) := by omega
    have factor : gain q=576 := by unfold gain;split <;> omega
    have hyp:=cell inv 14 27 576 0x2695dd778fb7c08f1755ff1e98cec46d 0xb16c14e2a7bdcef40fef86c7344b051108ad0d253db (q/27) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit4 : q%27=23
  · have eq : q=23+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 23 27 5120 0x34b341abda1d42e645e4f 0x644eb9a07282aa827edcd (q/27) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit5 : q%3=1
  · have eq : q=1+3*(q/3) := by omega
    have factor : gain q=576 := by unfold gain;split <;> omega
    have hyp:=cell inv 1 3 576 0xd1aff167d5093a922b6b785b47fafaa290cada4f 0x13694ee2bdf68cbc2f0ac46fab1b87240296e51 (q/3) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit6 : q%27=9
  · have eq : q=9+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 9 27 5120 0xc50912fb76b5f45aa9a60beb14629f3be4d 0x545ad9916f (q/27) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit7 : q%27=0
  · have eq : q=0+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 0 27 5120 0x2bec70d97aa8f36 0xa3b5c2f6a38c658cdb0a (q/27) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit8 : q%27=18
  · have eq : q=18+27*(q/27) := by omega
    have factor : gain q=5120 := by unfold gain;split <;> omega
    have hyp:=cell inv 18 27 5120 0x2ea041bf000de06de2fb59ab2c1ba4c1994d8bd7ded307a1afbab 0x1ead19a9ca8c2506135d5ce7 (q/27) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  by_cases hit9 : q%9=6
  · have eq : q=6+9*(q/9) := by omega
    have factor : gain q=576 := by unfold gain;split <;> omega
    have hyp:=cell inv 6 9 576 0x1a96c114f228d3b6171f0236d212e6ecfd749f529f 0x91c7e6de6bdf881 (q/9) (by decide +kernel)
    rw [←eq,←factor] at hyp
    exact hyp pay
  have hit10 : q%9=3 := by omega
  have eq : q=3+9*(q/9) := by omega
  have factor : gain q=576 := by unfold gain;split <;> omega
  have hyp:=cell inv 3 9 576 0x32713f055d3051dcbb6782bce88d20d44d1724a 0x5e074b4a5ed148a1c462a08bed5ab8121dfb636da0e595b523ef600 (q/9) (by decide +kernel)
  rw [←eq,←factor] at hyp
  exact hyp pay

private def small : List Form := [(1342,15552),(2683,31104),(3574,41472),(28594,331776),
  (101899,1179648),(101908,1179648),(407764,4718592)]

/-- A second certified word for the largest tier-four gate improves the
outer budget throughout the full eight-gate cylinder. -/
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
    have le:=Nat.mul_le_mul_right (value f q) (Nat.mul_le_mul_right (units (value f q%576)) g)
    exact le.trans_lt bound
  · exact heavy inv q pay

#print axioms cover
end CollatzConjecture.DeepTypedWords
