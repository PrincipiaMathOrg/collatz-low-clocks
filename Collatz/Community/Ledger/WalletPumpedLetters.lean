import Collatz.Community.Ledger.WalletPumpedContacts
namespace CollatzConjecture.WalletPumpedLetters
local notation "T" => shortcutStep
set_option maxRecDepth 10000
def arm (b:Bool) (z:ℕ):ℕ:=(if b then 9*z else z)-1
def length (b:Bool):ℕ:=if b then 11 else 1
def mult (b:Bool):ℕ:=if b then 2187 else 3
def excess (b:Bool):ℕ:=if b then 2443 else 0
def Move (b:Bool) (x y:ℕ):Prop:=2^(length b)*y=mult b*x+excess b
theorem letter {x y:ℕ} (b:Bool) (pos:0<x) (valid:Move b x y) (side:Bool):
    T^[length b] (arm side x)=arm (Bool.xor b side) y:=by
  cases b with
  | false=>
    change 2*y=3*x+0 at valid
    have x0:x=2*(x/2):=by omega
    have y0:y=3*(x/2):=by omega
    have hp:0<x/2:=by omega
    cases side <;> simp only [length,arm,Bool.false_eq_true,↓reduceIte,Bool.xor_false,Bool.false_xor,
      Function.iterate_one] <;> rw [y0] <;> nth_rw 1 [x0] <;> simp only [shortcutStep,Nat.even_iff] <;> split <;> omega
  | true=>
    change 2048*y=2187*x+2443 at valid
    have f:x=1279+2^11*(x/2048):=by omega
    have g:y=1367+2187*(x/2048):=by omega
    cases side
    · change T^[11] (x-1)=9*y-1
      rw [show x-1=1278+2^11*(x/2048) by omega,
        WalletDifferentSeeds.lift (z:=12302) (by decide +kernel) (o:=9) (by decide +kernel),g]
      omega
    · change T^[11] (9*x-1)=y-1
      rw [show 9*x-1=11510+2^11*(9*(x/2048)) by omega,
        WalletDifferentSeeds.lift (z:=1366) (by decide +kernel) (o:=5) (by decide +kernel),g]
      omega
def Linked : List Bool→ℕ→ℕ→Prop
  | [],x,y=>x=y
  | b::bs,x,y=>∃z,Move b x z ∧ Linked bs z y
def total : List Bool→ℕ | []=>0 | b::bs=>length b+total bs
def swap : List Bool→Bool | []=>false | b::bs=>Bool.xor b (swap bs)
theorem word {x y:ℕ} (bs:List Bool) (xp:0<x) (path:Linked bs x y) (side:Bool):
    T^[total bs] (arm side x)=arm (Bool.xor (swap bs) side) y:=by
  induction bs generalizing x side with
  | nil=>simpa [total,swap,Linked] using congrArg (arm side) path
  | cons b bs ih=>
    obtain ⟨z,step,tail⟩:=path
    have zp:0<z:=by cases b <;> simp [Move,length,mult,excess] at step <;> omega
    rw [total,Nat.add_comm,Function.iterate_add_apply,letter b xp step,ih zp tail]
    cases b <;> cases h:swap bs <;> cases side <;> simp [swap,h]
theorem disjoint {x y u v:ℕ} (left:Move false x u) (right:Move true y v): u%3≠v%3:=by
  change 2*u=3*x+0 at left
  change 2048*v=2187*y+2443 at right
  omega
#print axioms letter
#print axioms word
#print axioms disjoint
end CollatzConjecture.WalletPumpedLetters
