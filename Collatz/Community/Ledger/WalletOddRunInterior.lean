import Collatz.Community.Ledger.WalletHalfSignedPrice
namespace CollatzConjecture.WalletOddRunInterior
open WalletHalfSignedWords
open WalletReversibleOwner (run_sound)
open Row314CommonRank (parent Paid)
open OriginalMarkedOwner (tariff)
open private pay1 owner_converges from Collatz.Community.Ledger.WalletHalfSignedPrice
open private substitution from Collatz.Community.Ledger.WalletHalfSignedWords
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
private def r : Row := rows[1]'(by decide +kernel)
theorem donor {v h : ℕ} (addr : parent h=O.eval v) (lock : M∣Y v+1)
    (below : ∀ n,0<n → n≤2*B.eval v → ReachesOne n) : Paid tariff h :=by
  have chk : test r=true :=List.all_eq_true.mp checked r (List.getElem_mem (by decide +kernel))
  obtain ⟨first,second⟩:=Bool.and_eq_true_iff.mp chk
  obtain ⟨_,under,seed⟩:=of_decide_eq_true first
  have z : r.z=1 :=rfl
  rw [z] at seed
  have mod : Nat.ModEq M (Y v+1) (Y r.pos+1) := (Nat.mod_eq_zero_of_dvd lock).trans seed.symm
  have same : Nat.ModEq M (31381059609*v) (31381059609*r.pos) :=(mod.add_right_cancel' 1).add_left_cancel' 2185474636
  have q:=same.cancel_left_div_gcd (by decide +kernel : 0<M)
  have cop : M.gcd 31381059609=1 :=by decide +kernel
  have eq : Nat.ModEq M v r.pos :=by simpa only [cop,Nat.div_one] using q
  have rem : v%M=r.pos :=by
    change v%M=r.pos%M at eq
    exact eq.trans (Nat.mod_eq_of_lt under)
  let k:=v/M
  have val : v=r.pos+M*k :=by dsimp [k];rw [←rem,Nat.mod_add_div]
  cases ev : result r with
  | none => simp [ev] at second
  | some g =>
    have ck : price r g=true :=by simpa [ev] using second
    obtain ⟨pos,size,slope⟩:=of_decide_eq_true ck
    have np : 0<g.eval k :=by change 0<g.a+g.s*k;omega
    have small : g.eval k≤2*B.eval v :=by
      rw [val,←substitution]
      unfold AffineMergeChecker.Aff.eval
      calc
        _ ≤ 2*(restrict B r.pos).a+(2*(restrict B r.pos).s)*k :=Nat.add_le_add size (Nat.mul_le_mul_right k slope)
        _ = _ :=by ring
    have inv (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)
    apply pay1 v h addr (owner_converges v below)
    rw [val,←substitution]
    exact (run_sound inv k ev).mpr (below (g.eval k) np small)
#print axioms donor
end CollatzConjecture.WalletOddRunInterior
