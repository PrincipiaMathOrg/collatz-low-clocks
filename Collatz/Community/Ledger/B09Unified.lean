import Collatz.Community.Ledger.WalletBottomFork
import Collatz.Community.Ledger.AdjacentSmoothTransport

/-!
Six explicit comparison identities suffice for the whole B09 progression.
The parity argument is adapted from WalletBottomFork (Anton).
The last five inputs need not be cheaper in an arbitrary order.
-/
namespace CollatzConjecture.B09Transfer
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))

def g0 (j : ℕ) := 203707+248832*j
def g1 (j : ℕ) := 6518539+7962624*j
def g2 (j : ℕ) := 1931419+2359296*j
def g3 (j : ℕ) := 6518548+7962624*j
def g4 (j : ℕ) := 2444500+2985984*j
def g5 (j : ℕ) := 5794363+7077888*j

def Side (P : ℕ → Prop) (w : ℕ) :=
  (P (3*w-1) ↔ P (w-1)) ∨ (P (3*w-1) ↔ P (9*w-1))

include inv

private theorem pair {w : ℕ} (odd : w % 4 = 3) :
    P (w-1) ↔ P (3*w-1) := by
  have eq : shortcutStep (shortcutStep (w-1)) = shortcutStep (shortcutStep (3*w-1)) := by
    simp only [shortcutStep, Nat.even_iff]
    split_ifs <;> omega
  exact ((inv _).trans (inv _)).trans
    (Iff.trans (iff_of_eq (congrArg P eq)) ((inv _).trans (inv _)).symm)

theorem move {w : ℕ} (pos : 0 < w) : P (2*w-1) ↔ P (3*w-1) := by
  have eq : shortcutStep (2*w-1) = 3*w-1 := by
    simp only [shortcutStep, Nat.even_iff]
    split <;> omega
  exact (inv _).trans (iff_of_eq (congrArg P eq))

private theorem peel {w : ℕ} (pos : 0 < w) (ih : Side P (3*w)) : Side P (2*w) := by
  have a := move inv pos
  have b := move inv (w := 3*w) (by omega)
  have c := move inv (w := 9*w) (by omega)
  rw [show 2*(3*w)=3*(2*w) by omega] at b
  rw [show 2*(9*w)=9*(2*w) by omega, show 3*(9*w)=9*(3*w) by omega] at c
  rcases ih with l|r
  · exact Or.inl (b.trans (l.trans a.symm))
  · exact Or.inr (b.trans (r.trans c.symm))

theorem fork {w : ℕ} (pos : 0 < w) : Side P w := by
  suffices all : ∀ x, 0 < x → ∀ p, p%2=1 → Side P (p*x) by
    simpa only [one_mul] using all w pos 1 rfl
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx p hp
    by_cases ex : x%2=0
    · have sm := ih (x/2) (by omega) (by omega) (3*p) (by omega)
      rw [Nat.mul_assoc] at sm
      rw [show p*x=2*(p*(x/2)) from
        calc p*x = p*(2*(x/2)) := by rw [show 2*(x/2)=x by omega]
             _ = _ := by ring]
      exact peel inv (Nat.mul_pos (by omega) (by omega)) sm
    have odd : p*x%2=1 := by rw [Nat.mul_mod, hp, show x%2=1 by omega]
    by_cases e : (p*x)%4=3
    · exact Or.inl (pair inv e).symm
    · have j := pair inv (w := 3*(p*x)) (by omega)
      rw [show 3*(3*(p*x))=9*(p*x) by omega] at j
      exact Or.inr j

/-- The two cross-links suffice at every positive base, without a clock bound. -/
theorem cross {w : ℕ} (pos : 0<w)
    (first : P (w-1) ↔ P (27*w-1)) (second : P (9*w-1) ↔ P (81*w-1)) :
    P (w-1) ↔ P (3*w-1) := by
  have hi := fork inv (w:=9*w) (by omega)
  unfold Side at hi
  rw [show 3*(9*w)=27*w by omega, show 9*(9*w)=81*w by omega] at hi
  have t : P (27*w-1) ↔ P (9*w-1) := hi.elim id (fun e => e.trans second.symm)
  rcases fork inv pos with lo|lo
  · exact lo.symm
  · exact first.trans (t.trans lo.symm)

theorem edge0 (j : ℕ) :
    Q P (g0 j) ↔ (P (48341+59049*j) ↔ P (145022+177147*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=10) (r:=203707) (y:=48341) (c:=5)
    (β:=248832) (γ:=59049) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=10) (r:=1833362) (y:=145022) (c:=4)
    (β:=2239488) (γ:=177147) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q g0
  rw [show 9*(203707+248832*j)-1 = 1833362+2239488*j by omega]
  exact iff_congr l r

theorem edge1 (j : ℕ) :
    Q P (g1 j) ↔ (P (1305181+1594323*j) ↔ P (48340+59049*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=15) (r:=6518539) (y:=1305181) (c:=8)
    (β:=7962624) (γ:=1594323) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=15) (r:=58666850) (y:=48340) (c:=3)
    (β:=71663616) (γ:=59049) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q g1
  rw [show 9*(6518539+7962624*j)-1 = 58666850+71663616*j by omega]
  exact iff_congr l r

theorem edge2 (j : ℕ) :
    Q P (g2 j) ↔ (P (435061+531441*j) ↔ P (1305181+1594323*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=18) (r:=1931419) (y:=435061) (c:=10)
    (β:=2359296) (γ:=531441) (u:=9) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=18) (r:=17382770) (y:=1305181) (c:=9)
    (β:=21233664) (γ:=1594323) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q g2
  rw [show 9*(1931419+2359296*j)-1 = 17382770+21233664*j by omega]
  exact iff_congr l r

theorem edge3 (j : ℕ) :
    Q P (g3 j) ↔ (P (16114+19683*j) ↔ P (435061+531441*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=15) (r:=6518548) (y:=16114) (c:=4)
    (β:=7962624) (γ:=19683) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=15) (r:=58666931) (y:=435061) (c:=5)
    (β:=71663616) (γ:=531441) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q g3
  rw [show 9*(6518548+7962624*j)-1 = 58666931+71663616*j by omega]
  exact iff_congr l r

theorem edge4 (j : ℕ) :
    Q P (g4 j) ↔ (P (16114+19683*j) ↔ P (1305206+1594323*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=12) (r:=2444500) (y:=16114) (c:=3)
    (β:=2985984) (γ:=19683) (u:=729) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=12) (r:=22000499) (y:=1305206) (c:=5)
    (β:=26873856) (γ:=1594323) (u:=6561) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q g4
  rw [show 9*(2444500+2985984*j)-1 = 22000499+26873856*j by omega]
  exact iff_congr l r

theorem edge5 (j : ℕ) :
    Q P (g5 j) ↔ (P (3915620+4782969*j) ↔ P (435068+531441*j)) := by
  have l := shortcutLabel_add_mul_of_eq (k:=18) (r:=5794363) (y:=3915620) (c:=11)
    (β:=7077888) (γ:=4782969) (u:=27) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  have r := shortcutLabel_add_mul_of_eq (k:=18) (r:=52149266) (y:=435068) (c:=7)
    (β:=63700992) (γ:=531441) (u:=243) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) j
  unfold Q g5
  rw [show 9*(5794363+7077888*j)-1 = 52149266+63700992*j by omega]
  exact iff_congr l r

theorem transfer (j : ℕ)
    (a : Q P (g0 j)) (b : Q P (g1 j)) (c : Q P (g2 j))
    (d : Q P (g3 j)) (e : Q P (g4 j)) (f : Q P (g5 j)) : Q P (b9 j) := by
  have t := ((edge1 inv j).mp b).symm.trans (((edge2 inv j).mp c).symm.trans
    (((edge3 inv j).mp d).symm.trans ((edge4 inv j).mp e)))
  have u := ((edge5 inv j).mp f).symm
  have r := cross inv (w:=48341+59049*j) (by omega)
  rw [show 48341+59049*j-1=48340+59049*j by omega,
      show 27*(48341+59049*j)-1=1305206+1594323*j by omega,
      show 9*(48341+59049*j)-1=435068+531441*j by omega,
      show 81*(48341+59049*j)-1=3915620+4782969*j by omega,
      show 3*(48341+59049*j)-1=145022+177147*j by omega] at r
  apply (nine inv _).mpr
  unfold Near
  rw [← Nat.add_assoc, ← Nat.add_assoc 2]
  exact (r t u).trans ((edge0 inv j).mp a).symm

#print axioms transfer
end CollatzConjecture.B09Transfer


namespace CollatzConjecture.B09Order
open AdjacentSmoothTransport B09Transfer
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def Floor (x : ℕ) : Prop := x%144=91 ∨ x%288=244
def Zone (x : ℕ) : Prop := x%288=82
def Root (x : ℕ) : Prop := ∃ j, x=b9 j
def Marked (x : ℕ) : Prop :=
  ∃ j, x = g1 j ∨ x = g2 j ∨ x = g3 j ∨ x = g4 j ∨ x = g5 j

/-- Only a marked helper can change price. The price cap is one below its caller. -/
def cap (a s c k : ℕ) := if c%s=a then min k (b9 (c/s) - 1) else k
def rank (W : ℕ → ℕ) (c : ℕ) :=
  cap 6518539 7962624 c (cap 1931419 2359296 c (cap 6518548 7962624 c
    (cap 2444500 2985984 c (cap 5794363 7077888 c (W c)))))

abbrev Below (W : ℕ → ℕ) (P : ℕ → Prop) (x : ℕ) :=
  ∀ c, 0<c → c%9=1 → W c < W x → Q P c
abbrev Step (W : ℕ → ℕ) (P : ℕ → Prop) (x : ℕ) := Below W P x → Q P x
abbrev Schedule (W : ℕ → ℕ) :=
  (∀ j, b9 j ≤ W (b9 j)) ∧ (∀ j, W (g0 j) < W (b9 j))

variable {P : ℕ → Prop} {W : ℕ → ℕ} {x : ℕ}
  (inv : ∀ n, P n ↔ P (shortcutStep n))

theorem marked_floor {c : ℕ} (h : Marked c) : Floor c := by
  rcases h with ⟨j,rfl|rfl|rfl|rfl|rfl⟩ <;> unfold Floor <;>
    simp only [g1,g2,g3,g4,g5] <;> omega

theorem outside {c : ℕ} (h : Marked c) : ¬ Root c := by
  rintro ⟨j,rfl⟩
  have hf := marked_floor h
  unfold Floor b9 at hf
  omega

private theorem mod_index {x s a : ℕ} (h : x%s=a) : x=a+s*(x/s) :=
  h ▸ (Nat.mod_add_div x s).symm

theorem off (W : ℕ → ℕ) {c : ℕ} (n : ¬ Marked c) : rank W c = W c := by
  unfold rank cap
  rw [ite_eq_right (fun h => n ⟨_, Or.inl (mod_index h)⟩),
      ite_eq_right (fun h => n ⟨_, Or.inr (Or.inl (mod_index h))⟩),
      ite_eq_right (fun h => n ⟨_, Or.inr (Or.inr (Or.inl (mod_index h)))⟩),
      ite_eq_right (fun h => n ⟨_, Or.inr (Or.inr (Or.inr (Or.inl (mod_index h))))⟩),
      ite_eq_right (fun h => n ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (mod_index h))))⟩)]

theorem unchanged314 (W : ℕ → ℕ) {c : ℕ} (hc : Zone c) : rank W c = W c := by
  apply off
  intro h
  have v := marked_floor h
  unfold Zone at hc
  unfold Floor at v
  omega

private theorem cut (a s c k : ℕ) : cap a s c k ≤ k := by
  unfold cap
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem lower (W : ℕ → ℕ) (c : ℕ) : rank W c ≤ W c :=
  (cut _ _ _ _).trans ((cut _ _ _ _).trans ((cut _ _ _ _).trans
    ((cut _ _ _ _).trans (cut _ _ _ _))))

private theorem own {a s : ℕ} (lt : a<s) (j k : ℕ) :
    cap a s (a+s*j) k < b9 j := by
  have r : (a+s*j)%s=a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have e : (a+s*j)/s=j := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lt,zero_add]
  rw [cap, ite_eq_left r, e]
  exact (min_le_right _ _).trans_lt (by unfold b9; omega)

theorem limits (W : ℕ → ℕ) (j : ℕ) :
    rank W (g1 j) < b9 j ∧ rank W (g2 j) < b9 j ∧
    rank W (g3 j) < b9 j ∧ rank W (g4 j) < b9 j ∧ rank W (g5 j) < b9 j := by
  unfold rank g1 g2 g3 g4 g5
  refine ⟨own (by decide) j _, ?_, ?_, ?_, ?_⟩
  · exact (cut _ _ _ _).trans_lt (own (by decide) j _)
  · exact (cut _ _ _ _).trans_lt ((cut _ _ _ _).trans_lt (own (by decide) j _))
  · exact (cut _ _ _ _).trans_lt ((cut _ _ _ _).trans_lt ((cut _ _ _ _).trans_lt
      (own (by decide) j _)))
  · exact (cut _ _ _ _).trans_lt ((cut _ _ _ _).trans_lt ((cut _ _ _ _).trans_lt
      ((cut _ _ _ _).trans_lt (own (by decide) j _))))

include inv in
theorem whole (rate : Schedule W) (j : ℕ) : Step (rank W) P (b9 j) := by
  intro prior
  have buy {c : ℕ} (pos : 0<c) (unit : c%9=1) (lt : rank W c < W (b9 j)) : Q P c := by
    apply prior _ pos unit
    rw [unchanged314 W (c:=b9 j) (by unfold Zone b9;omega)]
    exact lt
  obtain ⟨h1,h2,h3,h4,h5⟩ := limits W j
  exact transfer inv j
    (buy (by unfold g0; omega) (by unfold g0; omega) ((lower W _).trans_lt (rate.2 j)))
    (buy (by unfold g1; omega) (by unfold g1; omega) (h1.trans_le (rate.1 j)))
    (buy (by unfold g2; omega) (by unfold g2; omega) (h2.trans_le (rate.1 j)))
    (buy (by unfold g3; omega) (by unfold g3; omega) (h3.trans_le (rate.1 j)))
    (buy (by unfold g4; omega) (by unfold g4; omega) (h4.trans_le (rate.1 j)))
    (buy (by unfold g5; omega) (by unfold g5; omega) (h5.trans_le (rate.1 j)))

theorem preserved (h : ¬Marked x) (old : Step W P x) : Step (rank W) P x := by
  intro prev
  apply old
  intro c pos unit lt
  apply prev _ pos unit
  rw [off W h]
  exact (lower W c).trans_lt lt

/-- Only the marked families need an earlier proof. Recover the new induction
premises from the old ones by inner induction on their strictly smaller prices. -/
theorem rebuild (jobs : ∀ c, Marked c → Step (rank W) P c) (prior : Below W P x) :
    Below (rank W) P x := by
  have aux : ∀ k c, rank W c = k → 0<c → c%9=1 → k < W x → Q P c := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro c eq pos unit lt
      by_cases h : Marked c
      · apply jobs _ h
        intro y yp yu cost
        have sm := cost.trans_eq eq
        exact ih _ sm _ rfl yp yu (sm.trans lt)
      · rw [off W h] at eq
        exact prior c pos unit (eq ▸ lt)
  exact fun c pos unit lt => aux _ c rfl pos unit (lt.trans_le (lower W _))

include inv in
theorem criterion (rate : Schedule W) (S : ℕ → Prop)
    (old : (∀ x, 0<x → x%9=1 → Q P x) ↔ ∀ x, S x → Step W P x)
    (inside : ∀ x, S x → 0<x ∧ x%9=1)
    (place : ∀ x, Marked x → S x ∨ Q P x) :
    (∀ x, 0<x → x%9=1 → Q P x) ↔
      ∀ x, S x → ¬Root x → Step (rank W) P x := by
  constructor
  · intro all x sx _ _
    exact all x (inside x sx).1 (inside x sx).2
  · intro rest
    have jobs : ∀ c, Marked c → Step (rank W) P c := by
      intro c h
      rcases place c h with sc|done
      · exact rest c sc (outside h)
      · exact fun _ => done
    apply old.mpr
    intro c sc prev
    have p := rebuild jobs prev
    by_cases h : Root c
    · obtain ⟨j,rfl⟩ := h
      exact whole inv rate j p
    exact rest c sc h p

#print axioms whole
#print axioms criterion
end CollatzConjecture.B09Order

namespace CollatzConjecture.B09Unified
open AdjacentSmoothTransport B09Transfer B09Order
open WalletUnifiedResidual (Residual V)
open WalletBottomFork (Outside)
open WalletScaledReceipts (r0 r1 r2)
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

def price (J : ℕ → ℕ) := B09Order.rank (V J)
def Keep (J : ℕ → ℕ) (x : ℕ) := Residual J x ∧ Outside x

theorem schedule (J : ℕ → ℕ) : Schedule (V J) := by
  have cost := WalletBottomFork.face J
  have base (j : ℕ) : V J (b9 j) = b9 j :=
    cost _ (Or.inr (Or.inr (by unfold b9; omega)))
  refine ⟨fun j => (base j).ge, ?_⟩
  intro j
  rw [base, cost (g0 j) (Or.inr (Or.inl (by unfold g0; omega)))]
  unfold g0 b9
  omega

private theorem noTicket {x : ℕ} (m : Marked x) :
    WalletUniformScale.ticket x = false := by
  cases h : WalletUniformScale.ticket x
  · rfl
  obtain ⟨r,mem,good⟩ := List.any_eq_true.mp h
  obtain ⟨t,e⟩ := WalletScaledReceipts.owner (WalletScaledReceipts.valid mem) good
  have low : x%1024 = 779 ∨ x%1024 = 155 ∨ x%1024 = 788 ∨ x%1024 = 212 ∨ x%1024 = 571 := by
    rcases m with ⟨j,rfl|rfl|rfl|rfl|rfl⟩ <;> simp only [g1,g2,g3,g4,g5] <;> omega
  simp only [WalletScaledReceipts.book,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;>
    simp only [WalletScaledReceipts.B,r0,r1,r2] at e <;> omega

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))

include inv in
private theorem pure {x : ℕ} (J : ℕ → ℕ) (pos : 0<x)
    (noT : WalletUniformScale.ticket x = false)
    (u : WalletUniformScale.accepts J x = true) : Q P x := by
  obtain ⟨marked,top⟩ := Bool.and_eq_true_iff.mp u
  rcases Bool.or_eq_true_iff.mp marked with left|right
  · have e := WalletFifteenGap.sound inv (Bool.and_eq_true_iff.mp left).2
    have l := WalletUniformScale.lower x
    have r := WalletUniformScale.upper x pos
    have lab (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
    have a := lab 6 (64*x)
    have b := lab 6 (9*(64*x)-1)
    rw [l] at a
    rw [r] at b
    exact a.symm.trans (e.trans (b.trans (WalletFifteenGap.sound inv top).symm))
  · obtain ⟨r,mem,ok⟩ := List.any_eq_true.mp right
    have test : WalletScaledReceipts.Caller r x = true := by
      have eq : (64*x)%(64*r.bs)=64*r.b0 := of_decide_eq_true ok
      rw [Nat.mul_mod_mul_left] at eq
      exact decide_eq_true (Nat.eq_of_mul_eq_mul_left (by decide : 0<64) eq)
    have yes : WalletUniformScale.ticket x = true := List.any_eq_true.mpr ⟨r,mem,test⟩
    rw [noT] at yes
    contradiction

include inv in
theorem placement (J : ℕ → ℕ) (x : ℕ) (m : Marked x) : Keep J x ∨ Q P x := by
  have pos : 0<x := by
    rcases m with ⟨j,rfl|rfl|rfl|rfl|rfl⟩ <;> simp only [g1,g2,g3,g4,g5] <;> omega
  have floor := marked_floor m
  unfold Floor at floor
  have nt := noTicket m
  cases h : WalletUniformScale.accepts J x
  · left
    refine ⟨⟨pos,by omega,?_,h,nt,?_,?_⟩,?_⟩
    · exact floor.elim (fun v => Or.inr (Or.inl v)) Or.inl
    · intro t _; unfold WalletNativeAffordable.b WalletFifteenGap.B; omega
    · intro t; unfold WalletLiteralReciprocal.b; omega
    · unfold Outside; omega
  · exact Or.inr (pure inv J pos nt h)

include inv in
theorem all_b09 (J : ℕ → ℕ) (j : ℕ) :
    TriplingAgreementBelowWith (price J) P (b9 j) → Q P (b9 j) :=
  whole inv (schedule J) j

include inv in
theorem reduced (J : ℕ → ℕ) :
    (∀ x, 0<x → x%9=1 → Q P x) ↔
      ∀ x, Residual J x → Outside x → ¬Root x →
        TriplingAgreementBelowWith (price J) P x → Q P x := by
  have old : (∀ x, 0<x → x%9=1 → Q P x) ↔ ∀ x, Keep J x → Step (V J) P x := by
    rw [WalletBottomFork.criterion J inv]
    exact ⟨fun p x h => p x h.1 h.2,fun p x r o => p x ⟨r,o⟩⟩
  rw [B09Order.criterion inv (schedule J) (Keep J) old
    (fun _ h => ⟨h.1.1,h.1.2.1⟩) (placement inv J)]
  exact ⟨fun p x r o => p x ⟨r,o⟩, fun p x h => p x h.1 h.2⟩

theorem collatz_iff (J : ℕ → ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ x, Residual J x → Outside x → ¬Root x →
        TriplingAgreementBelowWith (price J) ReachesOne x → Q ReachesOne x := by
  have hp (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact (WalletBottomFork.collatz_iff J).trans ((WalletBottomFork.criterion J hp).symm.trans (reduced hp J))

#print axioms all_b09
#print axioms collatz_iff
end CollatzConjecture.B09Unified
