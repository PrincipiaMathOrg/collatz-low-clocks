import Collatz.Community.Ledger.WalletEntropyCover
import Collatz.Community.Ledger.OriginalEveryH1Clock
import Collatz.Community.Ledger.Lower16DutyCutoff
namespace CollatzConjecture.WalletEntropyCharts
open WalletEntropyDigits (tariff mask)
open WalletEntropyCover (cover)
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 16000
structure Chart where
  parent : ℕ→ℕ
  clock : ℕ
  a : ℕ
  s : ℕ
  b : ℕ
  t : ℕ
def Good (c : Chart) := Odd c.s ∧ Odd c.t ∧
  (∀ q,shortcutStep^[c.clock] (c.parent q)=c.a+c.s*q) ∧
  (∀ q,shortcutStep^[c.clock] (9*c.parent q-1)=c.b+c.t*q) ∧
  (∀ q,0<c.parent q ∧ q≤c.parent q) ∧
  ∀ q,c.a+c.s*q≤12*c.parent q ∧ c.b+c.t*q≤12*c.parent q
def whole : Chart where
  parent q:=82+576*q
  clock:=6
  a:=107
  s:=729
  b:=935
  t:=6561
theorem whole_good : Good whole :=
  ⟨by decide,by decide,fun q=>(OriginalEveryH1Clock.six q).1,fun q=>(OriginalEveryH1Clock.six q).2,
    fun q=>by change 0<82+576*q ∧ q≤82+576*q;omega,
    fun q=>by change 107+729*q≤12*(82+576*q) ∧ 935+6561*q≤12*(82+576*q);omega⟩
def hard : Chart where
  parent:=Lower16DutyEndpoints.b
  clock:=50
  a:=9*89603608130323343-7
  s:=9*3^39
  b:=2187*89603608130323343-1777
  t:=2187*3^39
theorem hard_good : Good hard :=by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  · intro q;change shortcutStep^[50] (Lower16DutyEndpoints.b q)=_
    rw [Lower16DutyEndpoints.lower];dsimp [hard,Lower16DutyEndpoints.X];omega
  · intro q;change shortcutStep^[50] (9*Lower16DutyEndpoints.b q-1)=_
    rw [Lower16DutyEndpoints.upper];dsimp [hard,Lower16DutyEndpoints.X];omega
  · intro q;have r:=(Lower16DutyCutoff.range q).1;unfold Lower16DutyEndpoints.X at r
    change 0<Lower16DutyEndpoints.b q ∧ q≤Lower16DutyEndpoints.b q;omega
  · intro q;have r:=(Lower16DutyCutoff.range q).1;unfold Lower16DutyEndpoints.X at r
    change (9*89603608130323343-7)+(9*3^39)*q≤12*Lower16DutyEndpoints.b q ∧ (2187*89603608130323343-1777)+(2187*3^39)*q≤12*Lower16DutyEndpoints.b q;omega
def Residual (B : ℕ) := ∀ k,B≤tariff*shortcutStep^[k] B ∨ B≤tariff*shortcutStep^[k] (9*B-1)
def shadow (chart : Chart) (n : ℕ) := cover chart.a chart.s chart.b chart.t n
theorem small (chart : Chart) (ok : Good chart) (n : ℕ) : (shadow chart n).card≤79*tariff*2^(19*n) :=
  WalletEntropyCover.card_cover chart.a chart.s chart.b chart.t ok.1 ok.2.1 n
theorem projection (chart : Chart) (ok : Good chart) {q : ℕ} (res : Residual (chart.parent q)) (n : ℕ) :
    q%2^(20*n)∈shadow chart n :=by
  obtain ⟨_,_,lower,upper,large,cheap⟩:=ok
  apply WalletEntropyCover.covers
  intro j scale
  by_contra miss
  obtain ⟨l,u⟩:=WalletEntropyDigits.transfer (large q).1 (scale.trans (large q).2)
    (cheap q).1 (cheap q).2 miss
  have either:=res (20*j+chart.clock)
  rw [Function.iterate_add_apply,Function.iterate_add_apply,lower,upper] at either
  rcases either with fail|fail <;> omega
#print axioms small
#print axioms projection
end CollatzConjecture.WalletEntropyCharts
