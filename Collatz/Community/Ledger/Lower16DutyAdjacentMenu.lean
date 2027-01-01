import Collatz.Community.Ledger.Lower16DutyAdjacent
namespace CollatzConjecture.Lower16DutyAdjacentMenu
open Lower16DutyEndpoints (X z)
open Lower16DutyIsolation (eval peers)
open Lower16DutyAdjacent (Digit bl bu dl du fl fu word)
open Lower16DutyContraction (steps1 steps2)
open NativeUpperPathAPI (Form)
open Lower16SiblingPaths (B accepts)
set_option maxHeartbeats 10000000
set_option maxRecDepth 60000

private theorem at_two (p n : ℕ) (pair : p%2=0) (low : p<5+8*n) : shortcutStep^[2] p<4+6*n :=by
  have first : shortcutStep p=p/2 :=by
    unfold shortcutStep
    exact if_pos ⟨p/2,by omega⟩
  change shortcutStep (shortcutStep p)<4+6*n
  rw [first];unfold shortcutStep;split_ifs <;> omega

private theorem advance (f : Form) (n j : ℕ) : eval f n (65+2*j)=shortcutStep^[2] (eval f n (63+2*j)) :=by
  unfold eval
  rw [show f.e+(65+2*j)=2+(f.e+(63+2*j)) by omega,Function.iterate_add_apply]

private theorem odd_tail (n : ℕ) (hit : (3^23*n)%8=3) : n%2=1 :=by
  have mod:=congrArg (fun k:ℕ=>k%2) hit
  change (3^23*n%8)%2=3%2 at mod
  rw [Nat.mod_mod_of_dvd _ (by decide : 2∣8),Nat.mul_mod,
    show (3^23:ℕ)%2=1 by decide,Nat.one_mul,Nat.mod_mod] at mod
  exact mod
private theorem peer_bound {q n k : ℕ} (oq : q%2=1) (on : n%2=1)
    (small : q≤3^23) (shape : 2+3^23*n=5+8*k) :
    (1+q*n)%2=0 ∧ 1+q*n<5+8*k :=by
  constructor
  · rw [Nat.add_mod,Nat.mul_mod,oq,on]
  · calc
      1+q*n ≤ 1+3^23*n :=Nat.add_le_add_left (Nat.mul_le_mul_right n small) 1
      _ < 2+3^23*n :=Nat.add_lt_add_right (by decide : 1<2) _
      _ = _ :=shape
theorem no_menu {t j w : ℕ} (hit : X t=86+2^43*(4^j*w)) (digit : Digit j w) {H : ℕ} (early : H≤65+2*j) :
    accepts (z t%2^H) H=false :=by
  let n:=3^j*w
  have mod : 3^23*n%8=3:=digit
  have odd :=odd_tail n mod
  have shape:=(Lower16DutyAdjacent.digit_values (3^23*n) mod).1
  have left0:=word bl steps2 hit
  have leftA : eval B (z t) (63+2*j)=5+8*((3^23*n)/8) :=left0.trans shape
  have neighbors : ∀ f∈peers,eval f (z t) (63+2*j)%2=0 ∧ eval f (z t) (63+2*j)<5+8*((3^23*n)/8) :=by
    intro f mem
    simp only [peers,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · rw [word bu steps1 hit];exact peer_bound (by decide) odd (by decide) shape
    · rw [word dl steps1 hit];exact peer_bound (by decide) odd (by decide) shape
    · rw [word du steps1 hit];exact peer_bound (by decide) odd (by decide) shape
    · rw [word fl steps1 hit];exact peer_bound (by decide) odd (by decide) shape
    · rw [word fu steps1 hit];exact peer_bound (by decide) odd (by decide) shape
  cases e : accepts (z t%2^H) H
  · rfl
  · obtain ⟨f,mem,good⟩:=Lower16DutyIsolation.first e
    have eq:=Lower16DutyIsolation.forward good early
    rw [advance B,advance f,leftA] at eq
    have exactLeft : shortcutStep^[2] (5+8*(3^23*n/8))=4+6*(3^23*n/8) :=by
      exact Lower16DutyAdjacent.early_value _
    rw [exactLeft] at eq
    obtain ⟨even,small⟩:=neighbors f mem
    have strict:=at_two _ _ even small
    exact False.elim ((Nat.ne_of_lt strict) eq.symm)
#print axioms no_menu
end CollatzConjecture.Lower16DutyAdjacentMenu
