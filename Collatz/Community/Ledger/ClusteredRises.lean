import Collatz.Community.Ledger.ClusterPeriod
import Collatz.Community.Ledger.HighRise

/- If there is at most one marked rise in any 72 consecutive steps,
   two consecutive high values are impossible from a low start.
   Choose one low start in every disjoint pair, then count the possible
   paths, with the lone marked position or its absence as label. -/
namespace CollatzConjecture.ClusteredRises
open Function CommonContinuation HighRise
set_option autoImplicit false
set_option maxHeartbeats 1800000

def Cluster (n x L : ℕ) : Prop :=
  ∃ i j, i< j ∧ j< i+72 ∧ j< L ∧ Mark n x i ∧ Mark n x j

theorem shift (n x j i : ℕ) : Mark n (shortcutStep^[j] x) i ↔ Mark n x (i+j) := by
  unfold Mark
  rw [←iterate_add_apply,←iterate_add_apply,show i+1+j=i+j+1 by omega]

theorem separated {n x L : ℕ} (hn : 1< n) (hc : 5*x≤16*n) (hs : ¬Cluster n x L)
    (i : ℕ) (hi : i≤ L) (hu : 16*n<5*shortcutStep^[i] x) :
    10*shortcutStep^[i] x ≤ 48*n+5 ∧
    ∃ j, i=j+1 ∧ Mark n x j ∧ 5*shortcutStep^[j] x≤16*n := by
  induction i with
  | zero => rw [iterate_zero_apply] at hu;omega
  | succ i ih =>
    have low : 5*shortcutStep^[i] x≤16*n := by
      by_contra! ht
      obtain ⟨h,j,he,m,_⟩ := ih (by omega) ht
      have hm : Mark n x i := by
        refine ⟨?_,hu⟩
        by_contra! heven
        have h0 : shortcutStep^[i] x%2=0 := by omega
        rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_zero h0] at hu
        omega
      exact hs ⟨j,i,by omega,by omega,by omega,m,hm⟩
    have step := hu
    rw [iterate_succ_apply',shortcutStep_eq_ite_mod] at step
    have odd : shortcutStep^[i] x%2=1 := by split_ifs at step <;> omega
    refine ⟨?_,i,rfl,⟨odd,hu⟩,low⟩
    rw [iterate_succ_apply',shortcutStep_of_mod_two_eq_one odd]
    omega

theorem label_exists {n x j L : ℕ} (hs : ¬Cluster n x L) (hj : j+72≤ L) :
    ∃ r : Fin 73, ∀ i, i<72 → (Mark n (shortcutStep^[j] x) i ↔ i=r.val) := by
  by_cases he : ∃ a, a<72 ∧ Mark n (shortcutStep^[j] x) a
  · obtain ⟨a,ha,hm⟩ := he
    refine ⟨⟨a,by omega⟩,?_⟩
    intro i hi
    change _ ↔ i=a
    refine ⟨fun h => ?_,fun e => by rwa [e]⟩
    rw [shift] at hm h
    rcases lt_trichotomy i a with hl|e|hl
    · exact (hs ⟨i+j,a+j,by omega,by omega,by omega,h,hm⟩).elim
    · exact e
    · exact (hs ⟨a+j,i+j,by omega,by omega,by omega,hm,h⟩).elim
  · refine ⟨⟨72,by decide⟩,?_⟩
    intro i hi
    change _ ↔ i=72
    exact ⟨fun h => (he ⟨i,hi,h⟩).elim,fun h => (hi.ne h).elim⟩

theorem distinct {n x L : ℕ} (hn : 2^40≤ n) (hL : L<3800179)
    (hf : ∀ i, i≤ L → n ≤ shortcutStep^[i] x) {i j : ℕ} (hi : i≤ L) (hj : j≤ L)
    (he : shortcutStep^[i] x=shortcutStep^[j] x) : i=j := by
  have aux : ∀ a b, a< b → b≤ L → shortcutStep^[a] x=shortcutStep^[b] x → False := by
    intro a b hab hb hab'
    have hp : shortcutStep^[b-a] (shortcutStep^[a] x)=shortcutStep^[a] x := by
      rw [←iterate_add_apply,Nat.sub_add_cancel hab.le,←hab']
    have := ClusterPeriod.long hn (x:=shortcutStep^[a] x) (p:=b-a)
      (by intro k hk;rw [←iterate_add_apply];exact hf _ (by omega)) (by omega) hp
    omega
  rcases lt_trichotomy i j with hl|e|hl
  · exact (aux _ _ hl hj he).elim
  · exact e
  · exact (aux _ _ hl hi he.symm).elim

/-- Every trajectory starting below the ceiling either drops below
    the floor or has two high odd outputs less than 72 positions apart. -/
theorem cluster_or_low {n x : ℕ} (hn : 2^40≤ n) (hu : n<2^71) (hc : 5*x≤16*n) :
    Cluster n x 3363914 ∨ ∃ i≤3363914, shortcutStep^[i] x< n := by
  by_contra! h
  obtain ⟨hs,hf⟩ := h
  have pairs : ∀ a : Fin 1681921, ∃ j, 2*a.val≤ j ∧ j≤2*a.val+1 ∧
      5*shortcutStep^[j] x≤16*n := by
    intro a
    by_cases hlow : 5*shortcutStep^[2*a.val+1] x≤16*n
    · exact ⟨_,by omega,le_rfl,hlow⟩
    obtain ⟨_,j,he,_,hl⟩ := separated (by omega : 1< n) hc hs (2*a.val+1)
      (by omega) (by omega)
    exact ⟨j,by omega,by omega,hl⟩
  choose f h1 h2 h3 using pairs
  let X (a : Fin 1681921) := shortcutStep^[f a] x
  have lim (a : Fin 1681921) : f a+72≤3363914 := by
    have := h2 a
    omega
  have hin : Injective X := by
    intro a b he
    have := distinct hn (by decide : 3363914<3800179) hf
      (i:=f a) (j:=f b) (by have := lim a;omega) (by have := lim b;omega) he
    have := h1 a
    have := h1 b
    have := h2 a
    have := h2 b
    apply Fin.ext
    omega
  have hlab : ∀ a, ∃ r : Fin 73, ∀ i, i<72 → (Mark n (X a) i ↔ i=r.val) :=
    fun a => label_exists hs (lim a)
  choose label lab using hlab
  have htag : ∀ a b, label a=label b → ∀ i, i<8*9 →
      (Mark n (X a) i ↔ Mark n (X b) i) := by
    intro a b he i hi
    rw [lab a i hi,lab b i hi,he]
  have size : 45*2^9*Fintype.card (Fin 73) < Fintype.card (Fin 1681921) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    decide
  obtain ⟨a,i,hi,hl⟩ := HighRise.force (q:=9) (by omega : 0< n) (by omega) (by omega)
    hin h3 label htag size
  unfold X at hl
  rw [←iterate_add_apply] at hl
  have := lim a
  exact hl.not_ge (hf _ (by omega))

theorem merge_or_cluster {n x : ℕ} (hn : 2^40≤ n) (hu : n<2^71)
    (hx : Linked n x) (hc : 5*x≤16*n) : MeetsSmaller n ∨ Cluster n x 3363914 := by
  rcases cluster_or_low hn hu hc with h|⟨i,_,h⟩
  · exact Or.inr h
  · left
    by_contra hno
    exact h.not_ge ((hx.future i).floor hno)

theorem start {n : ℕ} (hn : 2^40≤ n) (hu : n<2^71) :
    MeetsSmaller n ∨ Cluster n n 3363914 :=
  merge_or_cluster hn hu (self (by omega)) (by omega)

#print axioms cluster_or_low
#print axioms start
end CollatzConjecture.ClusteredRises
