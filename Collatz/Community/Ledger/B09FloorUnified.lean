import Collatz.Community.Ledger.WalletUnifiedResidual
import Collatz.Community.Ledger.AdjacentSmoothTransport

/-! A variable-clock descent test for B09. All inequalities are integral. -/
namespace CollatzConjecture.B09Floor
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def C : ℕ := 87833097830488226216
def Segment (P : ℕ → Prop) (B : ℕ) :=
  ∀ n, 0<n → C*n<B → (P n ↔ P 1)

private theorem step {n d : ℕ} (h : d ≤ n) :
    2*d^(n%2)*shortcutStep n ≤ (3*d+1)^(n%2)*n := by
  by_cases e : n%2=0
  · simp [shortcutStep,Nat.even_iff,e]; omega
  have o : n%2=1 := by omega
  rw [o,pow_one,pow_one,shortcutStep,ite_eq_right (by rw [Nat.even_iff];exact e)]
  calc
    _ = d*(2*((3*n+1)/2)) := by ring
    _ ≤ d*(3*n+1) := Nat.mul_le_mul_left _ (by omega)
    _ = 3*d*n+d := by ring
    _ ≤ 3*d*n+n := by omega
    _ = _ := by ring

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem growth {d : ℕ} (small : ∀ t, 0<t → t<d → (P t ↔ P 1))
    {n : ℕ} (pos : 0<n) (bad : ¬(P n ↔ P 1)) (k : ℕ) :
    2^k*d^(shortcutOddCount k n)*shortcutStep^[k] n ≤ (3*d+1)^(shortcutOddCount k n)*n := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have dn : d≤n := le_of_not_gt (fun lt => bad (small n pos lt))
    have h := ih (shortcutStep_pos pos) (fun e => bad ((inv n).trans e))
    rw [Function.iterate_succ_apply,shortcutOddCount_succ_mod,pow_add,pow_add,pow_succ]
    calc
      _ = (2*d^(n%2))*(2^k*d^(shortcutOddCount k (shortcutStep n))*shortcutStep^[k] (shortcutStep n)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = (3*d+1)^(shortcutOddCount k (shortcutStep n))*(2*d^(n%2)*shortcutStep n) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (step dn)
      _ = _ := by ring

private theorem small64 (t : ℕ) (pos : 0<t) (lt : t<64) : P t ↔ P 1 := by
  have h : ∀ i : Fin 64, 0 < i.val → (shortcutStep^[100] i.val = 1 ∨ shortcutStep^[100] i.val = 2) :=
    by decide +kernel
  rcases h ⟨t,lt⟩ pos with e|e
  · exact invariantLabel_of_iterate_eq inv e
  · exact (invariantLabel_of_iterate_eq inv e).trans (shortcutLabel_two_mul inv 1)

theorem lower {B n : ℕ} (seg : Segment P B) (pos : 0<n)
    (bad : ¬(P n ↔ P 1)) (k : ℕ) :
    2^k*64^(shortcutOddCount k n)*B ≤ C*193^(shortcutOddCount k n)*n := by
  have h := growth inv (small64 inv) pos bad k
  have e : B ≤ C*shortcutStep^[k] n := le_of_not_gt (fun lt =>
    bad ((invariantLabel_iterate inv k n).trans (seg _ (shortcutIterate_pos pos k) lt)))
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ e
    _ = C*(2^k*64^(shortcutOddCount k n)*shortcutStep^[k] n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left C h
    _ = _ := by rw [show 3*64+1 = (193:ℕ) by decide, Nat.mul_assoc]


omit inv in
private theorem budget {m p b q s : ℕ} (big : 65 ≤ s) (pos : 0 < q)
    (range : b ≤ s) (odds : p ≤ 19*s) (size : m ≤ 3^b*q) :
    C*193^p*m < 2^(32*s)*64^p*(4*(2^b*q)) := by
  have power : C < 4*2^s := lt_of_lt_of_le (by decide : C < 4*2^65)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) big))
  have prod : 2^s*3^b ≤ 3^s*2^b := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le range
    rw [pow_add,pow_add]
    calc
      _ = 2^b*3^b*2^e := by ring
      _ ≤ 2^b*3^b*3^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by ring
  have a : 3^s*193^(19*s) ≤ 2^(32*s)*64^(19*s) := by
    rw [pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have bnd : 3^s*193^p ≤ 2^(32*s)*64^p := by
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le odds
    rw [he,pow_add,pow_add,← Nat.mul_assoc,← Nat.mul_assoc] at a
    exact Nat.le_of_mul_le_mul_right
      (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 64 ≤ 193) e)) a)
      (by positivity : 0 < 64^e)
  calc
    _ ≤ C*193^p*(3^b*q) := Nat.mul_le_mul_left _ size
    _ < 4*2^s*193^p*(3^b*q) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right power (by positivity)) (by positivity)
    _ = 4*193^p*q*(2^s*3^b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ prod
    _ = 4*(2^b*q)*(3^s*193^p) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ bnd
    _ = _ := by ring

theorem low_count {B n b q s : ℕ} (seg : Segment P B) (big : 65 ≤ s)
    (pos : 0 < q) (hn : 0 < n) (range : b ≤ s)
    (wallet : 4*(2^b*q) ≤ B) (size : n ≤ 3^b*q)
    (odds : shortcutOddCount (32*s) n ≤ 19*s) : P n ↔ P 1 := by
  by_contra bad
  exact (budget big pos range odds size).not_ge
    (le_trans (Nat.mul_le_mul_left _ wallet) (lower inv seg hn bad (32*s)))

theorem post {j b q s : ℕ} (seg : Segment P (b9 j)) (big : 65 ≤ s)
    (range : b ≤ s) (eq : 48341+59049*j=2^b*q)
    (left : shortcutOddCount (32*s) (3^b*q-1) ≤ 19*s)
    (right : 65 ≤ b ∨ shortcutOddCount (32*s) q ≤ 19*s) : Q P (b9 j) := by
  have pos : 0 < q := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at eq;omega)
  have wallet : 4*(2^b*q) ≤ b9 j := by unfold b9;omega
  have compare : 2^b*q ≤ 3^b*q :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have l : P (3^b*q-1) ↔ P 1 :=
    low_count inv seg big pos (by omega) range wallet (by omega) left
  have r : P q ↔ P 1 := by
    rcases right with bigb|small
    · apply seg q pos
      have c : C < 4*2^b := lt_of_lt_of_le (by decide : C < 4*2^65)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bigb))
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right c pos) (by rw [Nat.mul_assoc];exact wallet)
    · exact low_count inv seg big pos pos range wallet
        (Nat.le_mul_of_pos_left _ (by positivity)) small
  rw [nine inv j]
  unfold Near
  rw [show 1+(48339+59049*j)=2^b*q-1 by omega,
      show 2+(48339+59049*j)=2^b*q by omega,
      shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul inv]
  exact l.trans r.symm

#print axioms lower
#print axioms post
end CollatzConjecture.B09Floor

namespace CollatzConjecture.B09Floor
open AdjacentSmoothTransport
open WalletUnifiedResidual (V)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

private theorem cap (J : ℕ → ℕ) (c : ℕ) :
    V J c ≤ 2311397311328637532 * TriplingJoint224225Seven.rank c := by
  have base := TriplingNineStackedThree.rank_le_seven c
  rw [show TriplingNineStackedThree.weight 5 = 2311397311328637532 by decide] at base
  have small : c ≤ TriplingJoint224225Seven.rank c := by
    by_cases e : TriplingJoint224225Seven.Free c
    · exact (TriplingChargedClassRank.rank_free e).ge
    · have t : TriplingJoint224225Seven.rank c = 152*c := TriplingChargedClassRank.rank_charged e
      omega
  unfold V WalletSelectiveQuote.W
  split
  · unfold WalletUnifiedResidual.quote WalletQuoteUnion.quote WalletUniformScale.quote WalletNativeAffordable.quote
    split <;> omega
  · exact base

/-- The original Seven descent theorem buys an initial segment at the actual Unified price. -/
theorem segment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {J : ℕ → ℕ} {B : ℕ} (bot : TriplingNineStackedThree.Bottom B)
    (prior : TriplingAgreementBelowWith (V J) P B) : Segment P B := by
  have paid : V J B = B := WalletSelectiveQuote.bottom_price (WalletUnifiedResidual.program J) bot
  intro n pos lt
  unfold C at lt
  let U : ℕ → ℕ := fun c => if c=B then 38*n+1 else TriplingJoint224225Seven.rank c
  have le (c : ℕ) : U c ≤ TriplingJoint224225Seven.rank c := by
    unfold U
    split
    · subst c
      have := cap J B
      omega
    · exact le_rfl
  have price : TriplingChargedClassRank.Prices TriplingJoint224225Seven.marks U :=
    fun a k ok => (le _).trans (TriplingChargedClassRank.prices TriplingJoint224225Seven.marks a k ok)
  have short : TriplingAgreementBelowWith U P B := by
    intro c pc ac fc
    apply prior c pc ac
    have ne : c≠B := by intro e; subst c;exact (lt_irrefl _ fc)
    simp [U,ne] at fc
    have := cap J c
    omega
  exact TriplingChargedClassRank.interval_of TriplingJoint224225SevenInterval.checked
    inv price short pos (by simp [U])

theorem unified {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {J : ℕ → ℕ} {j b q s : ℕ}
    (prior : TriplingAgreementBelowWith (V J) P (b9 j))
    (big : 65 ≤ s) (range : b ≤ s) (eq : 48341+59049*j=2^b*q)
    (left : shortcutOddCount (32*s) (3^b*q-1) ≤ 19*s)
    (right : 65 ≤ b ∨ shortcutOddCount (32*s) q ≤ 19*s) : Q P (b9 j) :=
  post inv (segment inv (Or.inr (Or.inr (by unfold b9;omega))) prior) big range eq left right

#print axioms segment
#print axioms unified
end CollatzConjecture.B09Floor
