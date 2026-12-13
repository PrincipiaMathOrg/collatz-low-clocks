import Collatz.Community.Ledger.WalletOptimalPruning
import Collatz.Community.Ledger.WalletClassCharacterization
namespace CollatzConjecture.WalletOptimalSlopes
open WalletWholeH1 (b low high)
open WalletOptimalPruning (Slot Excess)
open WalletWholePairBook (start coeff)
open WalletCashSlope (Pass)
open WalletSuffixKernel (M)
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
set_option exponentiation.threshold 8500
private theorem limit {j d R c z w : ℕ} (hi : j ≤ d) (big : 576*2^d ≤ R*(w*c))
    (pass : R*(z*c)<576*2^j) : z<w :=by
  by_contra! le
  have first:=Nat.mul_le_mul_left 576 (Nat.pow_le_pow_right (by decide : 0<2) hi)
  exact (not_lt_of_ge (first.trans (big.trans (Nat.mul_le_mul_left R (Nat.mul_le_mul_right c le))))) pass
private theorem late {a q j} (pass : Pass a q j) : 16 ≤ j:=by
  by_contra! short
  have k : 1 ≤ shortcutSlope j (start a q):=by have:=WalletProfileSlopes.one_or_three j (start a q);omega
  have large : 576*2^16 ≤ M*(1*coeff a):=by cases a <;> decide +kernel
  exact (not_lt_of_ge k) (limit (j:=j) (d:=16) (by omega) large pass)
private theorem smallL {q j} (lim : j ≤ 2139) (pass : Pass false q j) : shortcutSlope j (low q)<243 :=
  limit (d:=2139) lim (by decide +kernel : 576*2^2139 ≤ M*(243*729)) pass
private theorem smallH {q j} (lim : j ≤ 2139) (pass : Pass true q j) : shortcutSlope j (high q)<27 :=
  limit (d:=2139) lim (by decide +kernel : 576*2^2139 ≤ M*(27*6561)) pass
theorem necessary {q i j : ℕ} (li : i ≤ 2139) (uj : j ≤ 2139)
    (lp : Pass false q i) (up : Pass true q j) :
    ∃ C,C∈[266,356,820] ∧ Slot q C ∧ 2^2138∣81*low q+C :=by
  have lo:=smallL li lp
  have hi:=smallH uj up
  have later:=late lp
  have latest:=late up
  have good : ∃ C,C∈[266,356,820] ∧ Slot q C :=by
    rcases WalletOptimalPruning.classify q with ⟨k,le,hit⟩|p|p|p
    · rcases hit with l|u
      · exact False.elim ((not_lt_of_ge (l.trans (WalletProfileSlopes.mono (le.trans later) _))) lo)
      · exact False.elim ((not_lt_of_ge (u.trans (WalletProfileSlopes.mono (le.trans latest) _))) hi)
    · exact ⟨266,by simp,p⟩
    · exact ⟨356,by simp,p⟩
    · exact ⟨820,by simp,p⟩
  obtain ⟨C,mem,slot⟩:=good
  have stored:=slot
  obtain ⟨slope,_,_,price⟩:=stored
  have enough : 2138 ≤ i:=by
    by_contra! early
    have l : 81 ≤ shortcutSlope i (low q):=slope ▸ WalletProfileSlopes.mono later _
    exact (not_lt_of_ge l) (limit (d:=2137) (by omega) (by decide +kernel : 576*2^2137 ≤ M*(81*729)) lp)
  obtain ⟨z,eq⟩:=Nat.exists_eq_add_of_le later
  have product:=WalletProfileSlopes.product 16 z (low q)
  rw [←eq,slope] at product
  have unit : shortcutSlope z (shortcutStep^[16] (low q))=1:=by
    rcases WalletProfileSlopes.one_or_three z (shortcutStep^[16] (low q)) with h|h
    · exact h
    · omega
  obtain ⟨u,div⟩:=(pow_dvd_pow 2 (show 2122 ≤ z by omega)).trans (WalletProfileSlopes.constant unit)
  refine ⟨C,mem,slot,u,?_⟩
  rw [←price,div,←Nat.mul_assoc,show (65536:ℕ)*2^2122=2^2138 by decide +kernel]
#print axioms necessary
end CollatzConjecture.WalletOptimalSlopes
