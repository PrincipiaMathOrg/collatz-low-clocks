import Collatz.Community.Ledger.WalletTernaryTables
namespace CollatzConjecture.WalletTernaryBookCounts
open WalletTernaryPorts (Cell)
open WalletTernaryTables (book)
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000
def period (b:Bool):ℕ:=if b then 282429536481 else 94143178827
def weight (b:Bool):ℕ:=if b then 113470 else 7109
def disjoint : List Cell → Bool
  | []=>true
  | e::s=>s.all (fun f=>decide (e.r%(e.m.gcd f.m)≠f.r%(e.m.gcd f.m))) && disjoint s
def tally (b:Bool):Bool:=decide ((book b).all (fun e=>decide (e.m∣period b))=true ∧
    ((book b).map (fun e=>period b/e.m)).sum=weight b) && disjoint (book b)
theorem checked (b:Bool):tally b=true:=by cases b <;> decide +kernel
theorem separated {L:List Cell} (valid:disjoint L=true):L.Pairwise (fun e f=>∀t:ℕ,t%e.m=e.r→t%f.m≠f.r):=by
  induction L with
  | nil=>exact .nil
  | cons e s ih=>
    simp only [disjoint,Bool.and_eq_true] at valid
    refine .cons (fun f mem t x y=>?_) (ih valid.2)
    have neq:=of_decide_eq_true (List.all_eq_true.mp valid.1 f mem)
    apply neq
    calc
      _=(t%e.m)%(e.m.gcd f.m):=congrArg (·%(e.m.gcd f.m)) x.symm
      _=t%(e.m.gcd f.m):=Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)
      _=(t%f.m)%(e.m.gcd f.m):=(Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)).symm
      _=_:=congrArg (·%(e.m.gcd f.m)) y
theorem accounts (b:Bool):(book b).Pairwise (fun e f=>∀t:ℕ,t%e.m=e.r→t%f.m≠f.r) ∧
    (∀e∈book b,e.m∣period b) ∧ ((book b).map (fun e=>period b/e.m)).sum=weight b:=by
  have ok:=checked b
  simp only [tally,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨separated ok.2,fun e m=>of_decide_eq_true (List.all_eq_true.mp ok.1.1 e m),ok.1.2⟩
#print axioms accounts
end CollatzConjecture.WalletTernaryBookCounts
