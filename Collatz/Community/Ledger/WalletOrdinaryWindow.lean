import Collatz.Community.Ledger.WalletOrdinaryClock
import Collatz.Community.Ledger.WalletAffineOrbitBlocks
namespace CollatzConjecture.WalletOrdinaryWindow
open WalletWholeWindow (T)
open WalletThickOrbitBasins (FirstAt)
open WalletOrdinaryClock (First)
open WalletAffineOrbitBlocks (dyadic_pay)

theorem both (b : ℕ) (unit : ¬3∣b) (L m s H : ℕ) (mp : 0 < m) :
    ∃ t j c,H≤t ∧ H≤j ∧ t ≡ s [MOD m] ∧
      ∀ i≤L, FirstAt (t+i) b j ∧ First (t+i) b (j+c) :=by
  have bp : 0<b :=by by_contra! off;omega
  obtain ⟨f,r,_,_,join⟩:=WalletWholeWindow.extend (L+2*m) 0 0
  obtain ⟨u,e,large,eb,full⟩:=dyadic_pay f r b (2^f*b+H+1) unit
  let x:=r+2^f*u
  have ux : u≤x :=by have:=Nat.le_mul_of_pos_left u (Nat.two_pow_pos f);dsimp [x];omega
  obtain ⟨v,vs,phase⟩:=WalletThickOrbitBasins.offset x m s mp
  refine ⟨x+v,e+f,shortcutOddCount (e+f) x,by omega,by omega,phase,?_⟩
  intro i il
  let n:=x+(v+i)
  have within : v+i≤L+2*m :=by omega
  have start : T^[f] n=T^[f] x :=join (v+i) within u
  have atf : T^[f] n=2^e*b :=start.trans full
  have shortcut : FirstAt n b (e+f) :=by
    refine ⟨?_,?_⟩
    · rw [Function.iterate_add_apply,atf,WalletWholeWindow.halves]
    intro k short
    by_cases early : k<f
    · by_contra! small
      have low:=(WalletWholeWindow.lower n k).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) early.le) small)
      dsimp only [n] at low
      omega
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (show f≤k by omega)
    rw [Nat.add_comm f l,Function.iterate_add_apply,atf]
    by_contra! small
    have less : 2^l<2^e :=Nat.pow_lt_pow_right (by decide) (by omega)
    exact (Nat.mul_lt_mul_of_pos_right less bp).not_ge
      ((WalletWholeWindow.lower (2^e*b) l).trans (Nat.mul_le_mul_left _ small))
  have price : shortcutOddCount (e+f) n=shortcutOddCount (e+f) x :=by
    have c:=WalletOrdinaryClock.chart_counts join (v+i) u within
    change shortcutOddCount f n=shortcutOddCount f x at c
    change shortcutStep^[f] n=shortcutStep^[f] x at start
    rw [Nat.add_comm e f,shortcutOddCount_add,shortcutOddCount_add,c,start]
  rw [Nat.add_assoc]
  exact ⟨shortcut,price ▸ WalletOrdinaryClock.translate shortcut⟩
#print axioms both
end CollatzConjecture.WalletOrdinaryWindow
