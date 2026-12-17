import Collatz.Community.Ledger.WalletAffineClockGrade
namespace CollatzConjecture.WalletPhaseJump
open WalletAffineClockGrade (Sync)
local notation "T" => shortcutStep

def byte (i : ℕ) := (T^[8] i,shortcutSlope 8 i)
def lookup :=((List.range 256).map byte).toArray
def jump (x : ℕ) :=
  let p:=lookup[x%256]?.getD (0,0)
  p.1+p.2*(x/256)

theorem jump_eq (x : ℕ) : jump x=T^[8] x :=by
  have lt : x%256<256 :=Nat.mod_lt _ (by decide)
  have h : lookup[x%256]?=some (byte (x%256)) :=by
    simp [lookup,List.getElem?_eq_getElem,lt]
  unfold jump;rw [h]
  change T^[8] (x%256)+shortcutSlope 8 (x%256)*(x/256)=T^[8] x
  calc _ = T^[8] ((x%256)+2^8*(x/256)) :=(shortcutIterate_add_pow 8 _ _).symm
       _ = _ :=by rw [show (2:ℕ)^8=256 by decide,Nat.mod_add_div]

def scan : ℕ→ℕ→ℕ
  | 0,n=>n
  | k+1,n=>if n≤2 then n else scan k (jump n)

private theorem stay (n : ℕ) (small : n≤2) (k : ℕ) : T^[8*k] n=n :=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    have h : T^[8] n=n :=by interval_cases n <;> decide +kernel
    rwa [h]

theorem scan_eq (k n : ℕ) : scan k n=T^[8*k] n :=by
  induction k generalizing n with
  | zero=>rfl
  | succ k ih=>
    rw [scan]
    split
    · rename_i small;exact (stay n small _).symm
    · rw [ih,jump_eq,Nat.mul_succ,Function.iterate_add_apply]

def hit (x : ℕ) := decide (scan 88 x=scan 88 (9*x-1))
theorem hit_sound {x : ℕ} (h : hit x=true) : Sync x (9*x-1) :=by
  exact ⟨8*88,by simpa only [hit,decide_eq_true_eq,scan_eq] using h⟩

#print axioms hit_sound
end CollatzConjecture.WalletPhaseJump
