import Collatz.Community.Ledger.Row314HeavyWords

namespace CollatzConjecture.Row314HeavyWindows
open Finset Function Row314HeavyWords
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 10000

def Persistent (q a s : ℕ) : Prop :=
  ∀ n, 2746 ≤ n → period n ≤ buyer q → 21*n < shortcutOddCount (length n) (a+s*q)
def Hard (q : ℕ) : Prop := Persistent q 107 729 ∨ Persistent q 935 6561

def Entered (b : ℕ) : Prop :=
  ∃ i j, 0<shortcutStep^[i] b ∧ 0<shortcutStep^[j] (9*b-1) ∧
    bound * max (shortcutStep^[i] b) (shortcutStep^[j] (9*b-1)) < b

theorem entered {q : ℕ} (soft : ¬Hard q) : Entered (buyer q) := by
  unfold Hard Persistent at soft
  push Not at soft
  obtain ⟨⟨n,nb,nr,ng⟩,m,mb,mr,mg⟩:=soft
  refine ⟨clock n,clock m,?_⟩
  unfold clock
  rw [iterate_add_apply,iterate_add_apply,(shifts q).1,(shifts q).2]
  refine ⟨Monks.shortcut_iterate_pos (by unfold lower;omega) _,
    Monks.shortcut_iterate_pos (by unfold upper;omega) _,?_⟩
  rcases le_total (shortcutStep^[length n] (lower q)) (shortcutStep^[length m] (upper q)) with h|h
  · rw [max_eq_right h];exact compress mb mr (by unfold upper buyer;omega) mg
  · rw [max_eq_left h];exact compress nb nr (by unfold lower buyer;omega) ng

theorem only {q n : ℕ} (hit : Hard q) (nb : 2746≤n) (room : period n ≤ buyer q) :
    q%period n∈exceptSet n := by
  by_contra bad
  rcases hit with l | r
  · exact (Nat.not_le.mpr (l n nb room)) (light (fun h => bad (mem_union.mpr (.inl h))))
  · exact (Nat.not_le.mpr (r n nb room)) (light (fun h => bad (mem_union.mpr (.inr h))))

theorem block {a s n : ℕ} (odd : Odd s) (nb : 2746≤n)
    (room : period n ≤ a) (X : Finset ℕ)
    (within : ∀ i∈X, i<period n ∧ Hard (a+s*i)) : X.card ≤ 2^(34*n+1) := by
  apply le_trans _ (both_count n)
  apply card_le_card_of_injOn (fun i => (a+s*i)%period n)
  · intro i hi
    exact only (within i hi).2 nb (by unfold buyer;omega)
  · intro i hi j hj same
    have cop : Nat.Coprime (period n) s := (Nat.coprime_two_left.mpr odd).pow_left _
    have eq : a+s*i ≡ a+s*j [MOD period n] := same
    have cancel : i%period n=j%period n := Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel' a eq)
    simpa [Nat.mod_eq_of_lt (within i hi).1,Nat.mod_eq_of_lt (within j hj).1] using cancel

private theorem outer {a s n : ℕ} (odd : Odd s) (nb : 2746≤n) (X : Finset ℕ)
    (within : ∀ i∈X, period n ≤ i ∧ i<period (n+1) ∧ Hard (a+s*i)) :
    X.card ≤ 2^35*2^(34*n+1) := by
  have step : period (n+1)=2^35*period n := by
    unfold period length;rw [Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_comm]
  apply le_trans _ (Nat.mul_le_mul_left (2^35) (both_count n))
  generalize (2:ℕ)^35=R at step ⊢
  rw [←card_range R,←card_product]
  apply card_le_card_of_injOn (fun i => (i / period n,(a+s*i)%period n))
  · intro i hi
    have p := (within i hi).1
    have q := (within i hi).2.1
    have h := (within i hi).2.2
    rw [step] at q
    apply mem_product.mpr
    refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr q),only h nb ?_⟩
    have le:=Nat.le_mul_of_pos_left i (show 0<s by rcases odd with ⟨t,ht⟩;omega)
    unfold buyer;omega
  · intro i hi j hj same
    have d : i/period n=j/period n := congrArg Prod.fst same
    have eq : a+s*i ≡ a+s*j [MOD period n] := congrArg Prod.snd same
    have cop : Nat.Coprime (period n) s := (Nat.coprime_two_left.mpr odd).pow_left _
    have e : i%period n=j%period n := Nat.ModEq.cancel_left_of_coprime cop
      (Nat.ModEq.add_left_cancel' a eq)
    exact (Nat.mod_add_div i (period n)).symm.trans
      (by rw [d,e];exact Nat.mod_add_div j (period n))

/-- Uniform in the starting cofactor and every odd stride, including arbitrary powers of three. -/
theorem window {a s n : ℕ} (odd : Odd s) (nb : 2746≤n) (X : Finset ℕ)
    (within : ∀ i∈X, i<period n ∧ Hard (a+s*i)) :
    X.card ≤ period 2746 + 5*2^(34*n) := by
  induction n, nb using Nat.le_induction generalizing X with
  | base =>
    have h : X ⊆ range (period 2746) := fun i hi => mem_range.mpr (within i hi).1
    exact (card_le_card h).trans (by rw [card_range];omega)
  | succ n nb ih =>
    have lo := ih (X.filter (fun i => i<period n)) (by
      intro i hi;obtain ⟨x,y⟩:=mem_filter.mp hi;exact ⟨y,(within i x).2⟩)
    have hi := outer (a:=a) odd nb (X.filter (fun i => ¬ i<period n)) (by
      intro i hi;obtain ⟨x,y⟩:=mem_filter.mp hi;exact ⟨le_of_not_gt y,within i x⟩)
    have split := card_filter_add_card_filter_not (s:=X) (fun i => i<period n)
    rw [Nat.mul_add,Nat.mul_one,pow_add]
    rw [pow_succ (2:ℕ) (34*n)] at hi
    omega

#print axioms entered
#print axioms only
#print axioms block
#print axioms window
end CollatzConjecture.Row314HeavyWindows
