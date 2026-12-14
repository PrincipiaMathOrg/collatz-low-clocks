import Collatz.Community.Ledger.FundedPopulationPadding
import Collatz.Community.Ledger.FundedPopulationStrip
import Collatz.Community.Ledger.FundedPopulationCensus
namespace CollatzConjecture.FundedPopulationHorizon
open Function FundedPopulationStrip
set_option maxRecDepth 7000
set_option maxHeartbeats 2100000

def good (m : ℕ) := FundedPopulationCensus.kept (3^(lower m)*K) 1 (3^(upper m)*K) 10 (9*m)

theorem info {m v : ℕ} (np : 0 < m) (mem : v∈good m) :
    v<2^(E m) ∧ 3*2^(E m)≤4*v ∧ v%27=1 ∧ ∀ j ≤ E m,
      (1≤3^(lower m)*K*v → |MixedParityEnergy.score j (3^(lower m)*K*v-1)|≤2*(9*m)) ∧
      (10≤3^(upper m)*K*v → |MixedParityEnergy.score j (3^(upper m)*K*v-10)|≤2*(9*m)) := by
  have shape : MixedParityMesh.cut (9*m)=E m := by unfold MixedParityMesh.cut E;omega
  have get:=FundedPopulationCensus.read (A:=3^(lower m)*K) (c:=1) (D:=3^(upper m)*K) (z:=10)
    (by omega : 0 < 9*m) mem
  rwa [shape] at get

theorem inside {m v : ℕ} (np : 0 < m) (mem : v∈good m) (j : ℕ)
    (time : j ≤ max 768 (b m v).log2) : 2 < shortcutStep^[j] (b m v) ∧
    b m v+288<128*shortcutStep^[j] (b m v) ∧
    shortcutStep^[j] (b m v)≠shortcutStep^[j] (9*b m v-1) := by
  obtain ⟨cap,loBand,phase,words⟩:=info np mem
  have pv : 0 < v := by omega
  obtain ⟨_,orig⟩:=shape m v pv
  obtain ⟨lo,hi⟩:=endpoints m v pv
  have moneyBase : 0< K*v := by unfold K;positivity
  have cutM : E m=120*(9*m) := by unfold E;omega
  have powerA : a m=786+48*(9*m) := by unfold a;omega
  have powerL : lower m=773+48*(9*m) := by unfold lower;omega
  have plusL : 3^(lower m)*K*v-1=shortcutStep^[a m] (b m v) := by rw [Nat.mul_assoc];omega
  have plusU : 3^(upper m)*K*v-10=shortcutStep^[a m] (9*b m v-1) := by rw [Nat.mul_assoc];omega
  have nzL : 1≤3^(lower m)*K*v := by rw [Nat.mul_assoc];omega
  have nzU : 10≤3^(upper m)*K*v := by rw [Nat.mul_assoc];omega
  have price : (2:ℕ)^76≤3^(upper m) := (by decide +kernel : (2:ℕ)^76≤3^521).trans
    (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by unfold upper;omega))
  have size : 3000< b m v := by
    have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 12≤ a m)
    have q:=Nat.le_mul_of_pos_right (2^(a m)) moneyBase;omega
  have capB : b m v<2^(a m+E m+75) := by
    have small : K*v<2^75*2^(E m) :=
      Nat.mul_lt_mul_of_lt_of_le (by decide +kernel : K<2^75) cap.le (Nat.two_pow_pos _)
    have both:=Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos (a m))
    rw [←orig,←pow_add,←pow_add,show a m+(75+E m)=a m+E m+75 by omega] at both;omega
  have lim:=(Nat.log2_lt (by omega : b m v≠0)).mpr capB
  have late (h : ℕ) (clock : h≤ E m+75) :
      b m v ≤ shortcutStep^[a m+h] (b m v) ∧
      shortcutStep^[a m+h] (9*b m v-1)+1 < shortcutStep^[a m+h] (b m v) := by
    let i:=min h (E m)
    have jh : i≤ h:=min_le_left ..;have je : i≤ E m:=min_le_right ..
    have pad : h≤ i+75 := by dsimp [i];omega
    obtain ⟨left,right⟩:=words i je
    have sl:=left nzL;have su:=right nzU
    rw [plusL,powerA] at sl;rw [plusU,powerA] at su
    have small : 2^h≤3^(upper m)*(K*v) := by
      have q:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) clock
      rw [pow_add,Nat.mul_comm] at q
      have kpos : v≤ K*v := Nat.le_mul_of_pos_left _ (by decide +kernel : 0< K)
      have un:=Nat.mul_le_mul_left (2^75) (by omega : 2^(E m)≤2*(K*v))
      rw [←Nat.mul_assoc] at un
      exact q.trans (un.trans (Nat.mul_le_mul_right _ price))
    rw [powerA,powerL] at lo
    rw [powerA] at hi orig ⊢
    exact FundedPopulationPadding.padded (pad:=75) (p₀:=773) (a₀:=786)
      (b:=b m v) (d:=101) (q:=upper m) (n:=9*m) (v:=K*v)
      (by rwa [←cutM]) jh pad moneyBase (by decide) orig (by decide +kernel)
      (by unfold upper;omega) small lo hi sl su
  by_cases early : j≤ a m
  · have floor:=ExactGateReflection.bound (n:=b m v) (d:=101) (j:=j) (by decide)
      (by rw [orig];exact (pow_dvd_pow 2 early).trans (dvd_mul_right ..))
    have apart:=(late 0 (Nat.zero_le _)).2
    simp only [Nat.add_zero] at apart
    refine ⟨by omega,by omega,?_⟩;intro same
    have eq : shortcutStep^[a m] (b m v)=shortcutStep^[a m] (9*b m v-1) := by
      rw [show a m=(a m-j)+j by omega,iterate_add_apply _ _ j (b m v),iterate_add_apply _ _ j (9*b m v-1),same]
    omega
  have aBase : 768≤ a m := by unfold a;omega
  obtain ⟨floor,apart⟩:=late (j-a m) (by omega)
  rw [show a m+(j-a m)=j by omega] at floor apart;omega

#print axioms info
#print axioms inside
end CollatzConjecture.FundedPopulationHorizon
