import Collatz.Community.Ledger.Row314M331FourSeals
import Collatz.Community.Ledger.Row314M331WordDisjoint
import Collatz.Community.Ledger.Row314M331ExactClasses

namespace CollatzConjecture.Row314M331FourClasses

open Row314M331FourSeals (Seal word trits offset donor)
open Row314M331TritDispatch (Realizes)
open Row314M331PairedWords (words connector)
open Row314M331MiddleDonor (owner issuer stock)
open Row314CommonRank (Paid)
open private to_arithmetic from Collatz.Community.Ledger.Row314M331PaidClasses
open private connector_data from Collatz.Community.Ledger.Row314M331PairedWords
open private difference from Collatz.Community.Ledger.Row314M331ExactClasses
set_option maxRecDepth 50000
set_option maxHeartbeats 1500000

def Source (z : Seal) (xs : List (ℕ×ℕ)) (s : ℕ) : Prop :=
  ∃ v d, s=18+27*v ∧ Realizes (word z::xs) (donor z d) (connector v)

abbrev modulus (z : Seal) (xs : List (ℕ×ℕ)) := (3^19)^xs.length * 3^(22+trits z)

private theorem word_ok (z:Seal) : word z ∈ words := by cases z <;> decide +kernel
private theorem bound {w : ℕ × ℕ} (mem : w ∈ words) : w.2<3^19 :=
  of_decide_eq_true (List.all_eq_true.mp (show words.all (fun p => decide (p.2 < 3^19)) = true by decide +kernel) w mem)

private theorem donor_formula (z : Seal) (d : ℕ) :
    donor z d = (word z).1 + 2^30 * (offset z + 3^(trits z)*d) := by
  cases z <;> dsimp [donor,word,offset,trits] <;> omega

theorem priced {xs : List (ℕ×ℕ)} {z : Seal} {s : ℕ}
    (ok : ∀ w ∈ xs, w ∈ words) (src : Source z xs s) : Paid stock (issuer s) := by
  obtain ⟨v,d,rfl,path⟩ := src
  have admitted (w) (hw : w ∈ word z :: xs) : w ∈ words := by
    rcases List.mem_cons.mp hw with rfl | ha
    · exact word_ok z
    · exact ok _ ha
  obtain ⟨l,u,b⟩ := Row314M331PairedReturn.chain_contacts
      (Row314M331PairedWords.follows (to_arithmetic path admitted))
  obtain ⟨lc,uc,price⟩ := connector_data v
  apply Or.inr; apply Or.inr; apply Or.inl
  rw [Row314M331MiddleDonor.parent_issuer]
  refine ⟨donor z d, by cases z <;> dsimp [donor] <;> omega,
    by cases z <;> dsimp [donor] <;> omega, ?_, ⟨0,24+30*(word z::xs).length,?_⟩,
    ⟨0,24+30*(word z::xs).length,?_⟩⟩
  · rw [Row314M331FourSeals.actual_stock]
    exact ((Nat.mul_le_mul_left _ b).trans_lt price).trans_le (Row314M331MiddleDonor.owner_budget _)
  · rw [Function.iterate_add_apply,l,lc,Function.iterate_zero_apply]
  · rw [Function.iterate_add_apply,u,uc,Function.iterate_zero_apply]

theorem classes (z : Seal) (xs : List (ℕ×ℕ)) (ok : ∀ w ∈ xs, w ∈ words) :
    ∃ r < modulus z xs, ∀ n, Source z xs (r+modulus z xs*n) := by
  obtain ⟨r,hr,c,prev⟩ := Row314M331TritDispatch.all_words xs (fun w h => bound (ok w h))
  let e := 48+30*xs.length
  let m := (3^19)^xs.length
  let h := 3^(19+trits z)
  let a := (word z).1
  let b := (word z).2
  let o := offset z
  have odd : h%2=1 := by cases z <;> decide +kernel
  have room : b+3^19*o < h := by cases z <;> decide +kernel
  obtain ⟨i,hi,q,t⟩ := Row314M331TritDispatch.select e c h (b+3^19*o) odd room
  have per : modulus z xs = 27*(m*h) := by cases z <;> dsimp [modulus,m,h,trits] <;> ring
  have small : r+m*i < m*h := by
    calc r+m*i < m*(i+1) := by rw [Nat.mul_succ]; omega
         _ ≤ _ := Nat.mul_le_mul_left _ hi
  refine ⟨18+27*(r+m*i), by rw [per]; omega, ?_⟩
  intro n
  let d := q+2^e*n
  refine ⟨r+m*(i+h*n),d,by rw [per]; ring, o+3^(trits z)*d, donor_formula z d, ?_⟩
  have shift : b+3^19*(o+3^(trits z)*d) = c+2^e*(i+h*n) := by
    calc b+3^19*(o+3^(trits z)*d) = (b+3^19*o)+h*q+h*(2^e*n) := by dsimp [h,d]; rw [pow_add]; ring
         _ = _ := by rw [←t]; ring
  change Realizes xs (b+3^19*(o+3^(trits z)*d)) _
  rw [shift]
  exact prev _

theorem disjoint {x y : Seal} {xs ys : List (ℕ×ℕ)} {s : ℕ}
    (xo : ∀ w ∈ xs, w ∈ words) (yo : ∀ w ∈ ys, w ∈ words)
    (one : Source x xs s) (two : Source y ys s) : x=y ∧ xs=ys := by
  obtain ⟨v,d,hs,p⟩ := one
  obtain ⟨v',d',ht,q⟩ := two
  have vv : v'=v := by omega
  subst v'
  have allow (z : Seal) (ws) (hyp : ∀ w ∈ ws, w ∈ words) : ∀ w ∈ word z::ws, w ∈ words := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact word_ok z
    · exact hyp _ h
  have eq := (Row314M331WordDisjoint.unique (allow _ _ xo) (allow _ _ yo)
    (show donor x d%9=1 by cases x <;> dsimp [donor] <;> omega)
    (show donor y d'%9=1 by cases y <;> dsimp [donor] <;> omega) p q).1
  obtain ⟨he,ht⟩ := List.cons.inj eq
  exact ⟨by cases x <;> cases y <;> first | rfl | exfalso; revert he; decide +kernel,ht⟩

private theorem parameter_mod {z : Seal} {xs : List (ℕ×ℕ)} {s t : ℕ}
    (one : Source z xs s) (two : Source z xs t) : s ≡ t [MOD modulus z xs] := by
  let u := 2^(30*xs.length+78)
  have mp : modulus z xs=3^(19*xs.length+(22+trits z)) := by rw [pow_add,pow_mul]
  have cop : Nat.Coprime (modulus z xs) u := by
    rw [mp]; exact ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  apply Nat.ModEq.cancel_left_of_coprime (c:=u) cop
  rw [Nat.modEq_iff_dvd]
  obtain ⟨v,d,rfl,p⟩ := one
  obtain ⟨w,e,rfl,q⟩ := two
  have eq := difference q p
  refine ⟨(2:ℤ)^30*((e:ℤ)-d), ?_⟩
  dsimp only [u,modulus]
  cases z <;> simp only [List.length_cons, pow_succ, donor, connector,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at eq <;>
    simp only [trits,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] <;>
    rw [pow_add (2:ℤ),pow_mul] <;> linear_combination -27 * eq

theorem exact_class (z : Seal) (xs : List (ℕ×ℕ)) (ok : ∀ w ∈ xs, w ∈ words) :
    ∃ r < modulus z xs, ∀ s, Source z xs s ↔ s % modulus z xs = r := by
  obtain ⟨r,hr,all⟩ := classes z xs ok
  have first : Source z xs r := by simpa using all 0
  refine ⟨r,hr,?_⟩
  intro s
  constructor
  · intro hs
    have eq := parameter_mod hs first
    change s%_=r%_ at eq
    simpa [Nat.mod_eq_of_lt hr] using eq
  · intro hs
    have eq := Nat.mod_add_div s (modulus z xs)
    rw [hs] at eq
    rw [←eq]
    exact all _

end CollatzConjecture.Row314M331FourClasses
