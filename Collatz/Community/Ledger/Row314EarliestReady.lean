import Collatz.Ledger.OddMergerObstruction

/-! Native port of kelvinleung's locally checked hundred-eighty-seventh-ready-split.lean
(n-7a752bd2e4, SHA-256 7ba02ba6...). Earliest Ready clock 33 with unique Family centre 335,
the first positive displacement 335+2^5513, the bridge 29-step identity and the s=2 bridge
centre first Ready at clock 99. -/

namespace CollatzConjecture.Row314EarliestReady
open Function

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 10000

private def onCycle (n : ℕ) : Prop := n=1 ∨ n=2
private def family (a : ℕ) : Prop := a%2=0 ∨ a%8=7
private def lower (a : ℕ) : ℕ := 82+288*a
private def upper (a : ℕ) : ℕ := 737+2592*a
private def ready (a j : ℕ) : Prop :=
  onCycle (shortcutStep^[j] (lower a)) ∧ onCycle (shortcutStep^[j] (upper a))
private instance (n : ℕ) : Decidable (onCycle n) := by unfold onCycle; infer_instance
private instance (a : ℕ) : Decidable (family a) := by unfold family; infer_instance
private instance (a j : ℕ) : Decidable (ready a j) := by unfold ready; infer_instance

private def backwardAll (accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => accept n
  | j+1,n => backwardAll accept j (2*n) &&
      (if n%3=2 then backwardAll accept j ((2*n-1)/3) else true)

private theorem preimage (x n : ℕ) (h : shortcutStep x=n) :
    x=2*n ∨ (n%3=2 ∧ x=(2*n-1)/3) := by
  by_cases parity : Even x
  · left
    simp [shortcutStep,parity] at h
    rw [Nat.even_iff] at parity
    omega
  · right
    simp [shortcutStep,parity] at h
    rw [Nat.even_iff] at parity
    omega

private theorem backwardAll_sound (accept : ℕ → Bool) {j n x : ℕ}
    (accepted : backwardAll accept j n=true) (onto : shortcutStep^[j] x=n) : accept x=true := by
  induction j generalizing n with
  | zero =>
    have same : x=n := by simpa using onto
    simpa [backwardAll, same] using accepted
  | succ j ih =>
    rw [iterate_succ_apply'] at onto
    rcases preimage _ _ onto with h | ⟨phase,h⟩
    · have hit := (Bool.and_eq_true_iff.mp accepted).1
      exact ih hit h
    · have hit := (Bool.and_eq_true_iff.mp accepted).2
      have branch : backwardAll accept j ((2*n-1)/3)=true := by simpa [phase] using hit
      exact ih branch h

private def topCheck (x : ℕ) : Bool :=
  if x%2592=737 then
    let a := x/2592
    if family a ∧ onCycle (shortcutStep^[33] (lower a)) then decide (a=335) else true
  else true

def Certificate33 : Prop := backwardAll topCheck 33 1=true ∧ backwardAll topCheck 33 2=true

theorem unique_at_33 (checked : Certificate33) {a : ℕ} (fam : family a) (seed : ready a 33) : a=335 := by
  have audit : topCheck (upper a)=true := by
    rcases seed.2 with one | two
    · exact backwardAll_sound topCheck checked.1 one
    · exact backwardAll_sound topCheck checked.2 two
  have phase : upper a%2592=737 := by unfold upper; omega
  have index : upper a/2592=a := by unfold upper; omega
  unfold topCheck at audit
  rw [ite_eq_left phase] at audit
  dsimp only at audit
  rw [index, ite_eq_left ⟨fam,seed.1⟩] at audit
  exact of_decide_eq_true audit

private theorem step_cycle {x : ℕ} (h : onCycle x) : onCycle (shortcutStep x) := by
  rcases h with h|h
  · rw [h]; exact Or.inr (by decide)
  · rw [h]; exact Or.inl (by decide)

private theorem cycle_iterate {x : ℕ} (h : onCycle x) (n : ℕ) : onCycle (shortcutStep^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact step_cycle ih

private theorem later {a j k : ℕ} (h : ready a j) (le : j≤k) : ready a k := by
  unfold ready
  rw [show k=k-j+j by omega,iterate_add_apply,iterate_add_apply]
  exact ⟨cycle_iterate h.1 _,cycle_iterate h.2 _⟩

theorem earliest_ready (checked : Certificate33) {a j : ℕ} (fam : family a) (seed : ready a j) : 33≤j := by
  by_contra! short
  have aEq := unique_at_33 checked fam (later seed (by omega))
  subst a
  have finite : ∀ j : Fin 33, ¬ ready 335 j := by decide +kernel
  exact finite ⟨j,short⟩ seed

theorem centre_335_ready : family 335 ∧ ready 335 33 := by decide +kernel

theorem earliest_positive_displacement (checked : Certificate33) {a j w : ℕ} (fam : family a) (seed : ready a j)
    (wp : 0<w) : 335+2^5513 ≤ a+2^(j+5480)*w := by
  have min := earliest_ready checked fam seed
  rcases (show j=33 ∨ 34≤j by omega) with rfl | gt
  · rw [unique_at_33 checked fam seed]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right (2^5513) wp) _
  · have pow : 335+2^5513 ≤ 2^5514 := by decide +kernel
    exact pow.trans ((Nat.pow_le_pow_right (by decide : 0<2) (show 5514≤j+5480 by omega)).trans
      ((Nat.le_mul_of_pos_right _ wp).trans (Nat.le_add_left ..)))

theorem bridge_upper_after_29 (s : ℕ) :
    shortcutStep^[29] (upper (2^24*s))=182+10460353203*s := by
  rw [show upper (2^24*s)=737+2^29*(81*s) by unfold upper; ring,
    shortcutIterate_add_pow, show shortcutStep^[29] 737=182 by decide +kernel,
    show shortcutSlope 29 737=3^17 by decide +kernel]
  ring

theorem bridge_two_ready_99 : ready (2^24*2) 99 := by decide +kernel

theorem bridge_two_first_ready (j : ℕ) (seed : ready (2^24*2) j) : 99≤j := by
  by_contra! short
  have finite : ∀ k : Fin 99, ¬ready (2^24*2) k := by decide +kernel
  exact finite ⟨j,short⟩ seed

#print axioms bridge_upper_after_29
#print axioms bridge_two_first_ready
#print axioms earliest_ready
#print axioms earliest_positive_displacement

private def frontier : ℕ → ℕ → List ℕ
  | 0,n => [n]
  | p+1,n => frontier p (2*n) ++ (if n%3=2 then frontier p ((2*n-1)/3) else [])

private theorem split_at (accept : ℕ → Bool) (p j n : ℕ) :
    backwardAll accept (j+p) n=(frontier p n).all (fun y => backwardAll accept j y) := by
  induction p generalizing n with
  | zero => simp [frontier]
  | succ p ih =>
    by_cases h : n%3=2 <;> simp [Nat.add_succ,backwardAll,frontier,ih,List.all_append,h]

private theorem a_1 : backwardAll topCheck 23 1=true := by decide +kernel
private theorem a_2 : backwardAll topCheck 23 2=true := by decide +kernel
private theorem a_3 : backwardAll topCheck 23 3=true := by decide +kernel
private theorem a_4 : backwardAll topCheck 23 4=true := by decide +kernel
private theorem a_5 : backwardAll topCheck 23 5=true := by decide +kernel
private theorem a_6 : backwardAll topCheck 23 6=true := by decide +kernel
private theorem a_7 : backwardAll topCheck 23 7=true := by decide +kernel
private theorem a_8 : backwardAll topCheck 23 8=true := by decide +kernel
private theorem a_10 : backwardAll topCheck 23 10=true := by decide +kernel
private theorem a_11 : backwardAll topCheck 23 11=true := by decide +kernel
private theorem a_12 : backwardAll topCheck 23 12=true := by decide +kernel
private theorem a_13 : backwardAll topCheck 23 13=true := by decide +kernel
private theorem a_16 : backwardAll topCheck 23 16=true := by decide +kernel
private theorem a_17 : backwardAll topCheck 23 17=true := by decide +kernel
private theorem a_20 : backwardAll topCheck 23 20=true := by decide +kernel
private theorem a_21 : backwardAll topCheck 23 21=true := by decide +kernel
private theorem a_22 : backwardAll topCheck 23 22=true := by decide +kernel
private theorem a_23 : backwardAll topCheck 23 23=true := by decide +kernel
private theorem a_24 : backwardAll topCheck 23 24=true := by decide +kernel
private theorem a_26 : backwardAll topCheck 23 26=true := by decide +kernel
private theorem a_32 : backwardAll topCheck 23 32=true := by decide +kernel
private theorem a_34 : backwardAll topCheck 23 34=true := by decide +kernel
private theorem a_35 : backwardAll topCheck 23 35=true := by decide +kernel
private theorem a_40 : backwardAll topCheck 23 40=true := by decide +kernel
private theorem a_42 : backwardAll topCheck 23 42=true := by decide +kernel
private theorem a_48 : backwardAll topCheck 23 48=true := by decide +kernel
private theorem a_52 : backwardAll topCheck 23 52=true := by decide +kernel
private theorem a_53 : backwardAll topCheck 23 53=true := by decide +kernel
private theorem a_64 : backwardAll topCheck 23 64=true := by decide +kernel
private theorem a_68 : backwardAll topCheck 23 68=true := by decide +kernel
private theorem a_69 : backwardAll topCheck 23 69=true := by decide +kernel
private theorem a_70 : backwardAll topCheck 23 70=true := by decide +kernel
private theorem a_75 : backwardAll topCheck 23 75=true := by decide +kernel
private theorem a_80 : backwardAll topCheck 23 80=true := by decide +kernel
private theorem a_84 : backwardAll topCheck 23 84=true := by decide +kernel
private theorem a_85 : backwardAll topCheck 23 85=true := by decide +kernel
private theorem a_96 : backwardAll topCheck 23 96=true := by decide +kernel
private theorem a_104 : backwardAll topCheck 23 104=true := by decide +kernel
private theorem a_106 : backwardAll topCheck 23 106=true := by decide +kernel
private theorem a_113 : backwardAll topCheck 23 113=true := by decide +kernel
private theorem a_128 : backwardAll topCheck 23 128=true := by decide +kernel
private theorem a_160 : backwardAll topCheck 23 160=true := by decide +kernel
private theorem a_168 : backwardAll topCheck 23 168=true := by decide +kernel
private theorem a_170 : backwardAll topCheck 23 170=true := by decide +kernel
private theorem a_192 : backwardAll topCheck 23 192=true := by decide +kernel
private theorem a_208 : backwardAll topCheck 23 208=true := by decide +kernel
private theorem a_212 : backwardAll topCheck 23 212=true := by decide +kernel
private theorem a_213 : backwardAll topCheck 23 213=true := by decide +kernel
private theorem a_226 : backwardAll topCheck 23 226=true := by decide +kernel
private theorem a_227 : backwardAll topCheck 23 227=true := by decide +kernel
private theorem a_256 : backwardAll topCheck 23 256=true := by decide +kernel
private theorem a_320 : backwardAll topCheck 23 320=true := by decide +kernel
private theorem a_336 : backwardAll topCheck 23 336=true := by decide +kernel
private theorem a_340 : backwardAll topCheck 23 340=true := by decide +kernel
private theorem a_341 : backwardAll topCheck 23 341=true := by decide +kernel
private theorem a_512 : backwardAll topCheck 23 512=true := by decide +kernel
private theorem a_640 : backwardAll topCheck 23 640=true := by decide +kernel
private theorem a_672 : backwardAll topCheck 23 672=true := by decide +kernel
private theorem a_680 : backwardAll topCheck 23 680=true := by decide +kernel
private theorem a_682 : backwardAll topCheck 23 682=true := by decide +kernel
private theorem a_1024 : backwardAll topCheck 23 1024=true := by decide +kernel
private theorem a_2048 : backwardAll topCheck 23 2048=true := by decide +kernel

private theorem cert_1 : backwardAll topCheck 33 1=true := by
  rw [show 33=23+10 by decide,split_at,
    show frontier 10 1 = [1024, 341, 340, 113, 336, 320, 106, 35, 104, 34, 11, 96, 256, 85, 84, 80, 26, 24, 64, 21, 20, 6, 16, 5, 4, 1] by decide +kernel]
  simp only [List.all_cons, List.all_nil, a_1, a_4, a_5, a_6, a_11, a_16, a_20, a_21, a_24, a_26, a_34, a_35, a_64, a_80, a_84, a_85, a_96, a_104, a_106, a_113, a_256, a_320, a_336, a_340, a_341, a_1024, Bool.and_self]

private theorem cert_2 : backwardAll topCheck 33 2=true := by
  rw [show 33=23+10 by decide,split_at,
    show frontier 10 2 = [2048, 682, 227, 680, 226, 75, 672, 640, 213, 212, 70, 23, 208, 69, 68, 22, 7, 192, 512, 170, 168, 160, 53, 52, 17, 48, 128, 42, 40, 13, 12, 32, 10, 3, 8, 2] by decide +kernel]
  simp only [List.all_cons, List.all_nil, a_2, a_3, a_7, a_8, a_10, a_12, a_13, a_17, a_22, a_23, a_32, a_40, a_42, a_48, a_52, a_53, a_68, a_69, a_70, a_75, a_128, a_160, a_168, a_170, a_192, a_208, a_212, a_213, a_226, a_227, a_512, a_640, a_672, a_680, a_682, a_2048, Bool.and_self]

theorem certificate_complete : Certificate33 := ⟨cert_1,cert_2⟩

theorem global_earliest_ready {a j : ℕ} (fam : family a) (seed : ready a j) : 33≤j :=
  earliest_ready certificate_complete fam seed

theorem global_first_positive_displacement {a j w : ℕ} (fam : family a) (seed : ready a j)
    (wp : 0<w) : 335+2^5513≤a+2^(j+5480)*w :=
  earliest_positive_displacement certificate_complete fam seed wp

#print axioms global_earliest_ready
#print axioms global_first_positive_displacement
end CollatzConjecture.Row314EarliestReady
