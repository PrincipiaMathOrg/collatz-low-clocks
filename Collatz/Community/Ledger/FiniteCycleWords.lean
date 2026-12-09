import Collatz.Ledger.CycleRealization

namespace CollatzConjecture.FiniteCycleWords

def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k+1, B => (List.range B).flatMap fun a =>
      (words k (B-(a+1))).map (fun w => (a+1)::w)

theorem mem_words_of_bounds (w : List ℕ) (k B : ℕ)
    (hlen : w.length=k) (hpos : ∀ a ∈ w,0<a) (hsum : w.sum≤B) :
    w∈words k B := by
  induction k generalizing w B with
  | zero =>
    have hw : w=[] := List.length_eq_zero_iff.mp hlen
    subst w
    simp [words]
  | succ k ih =>
    cases w with
    | nil => simp at hlen
    | cons a w =>
      have ha : 0<a := hpos a (by simp)
      have hp : ∀ b∈w,0<b := fun b hb => hpos b (List.mem_cons_of_mem a hb)
      have hl : w.length=k := by simpa using hlen
      have hs : a+w.sum≤B := by simpa using hsum
      have ht : w.sum≤B-((a-1)+1) := by omega
      have hm := ih w (B-((a-1)+1)) hl hp ht
      simp only [words,List.mem_flatMap,List.mem_map,List.mem_range]
      refine ⟨a-1,by omega,w,hm,?_⟩
      have he : a-1+1=a := by omega
      rw [he]

theorem bounds_of_mem_words {w : List ℕ} {k B : ℕ} (h : w∈words k B) :
    w.length=k ∧ (∀ a∈w,0<a) ∧ w.sum≤B := by
  induction k generalizing w B with
  | zero =>
    simp only [words,List.mem_singleton] at h
    subst w
    simp
  | succ k ih =>
    simp only [words,List.mem_flatMap,List.mem_map,List.mem_range] at h
    obtain ⟨a,ha,v,hv,rfl⟩ := h
    obtain ⟨hl,hp,hs⟩ := ih hv
    refine ⟨by simp [hl],?_,?_⟩
    · intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl|hb
      · omega
      · exact hp b hb
    · simp only [List.sum_cons]
      omega

theorem mem_words_iff (w : List ℕ) (k B : ℕ) :
    w∈words k B ↔ w.length=k ∧ (∀ a∈w,0<a) ∧ w.sum≤B :=
  ⟨bounds_of_mem_words,fun h => mem_words_of_bounds w k B h.1 h.2.1 h.2.2⟩

def excluded (w : List ℕ) : Bool :=
  decide (cycleDenominatorNat w=0 ∨ ¬cycleDenominatorNat w∣wordNumerator w)

def check (k B : ℕ) : Bool := (words k B).all excluded

theorem check_sound {k B : ℕ} (hc : check k B=true) {w : List ℕ}
    (hw : w∈words k B) :
    cycleDenominatorNat w=0 ∨ ¬cycleDenominatorNat w∣wordNumerator w := by
  have hp := (List.all_eq_true.mp hc) w hw
  simpa [excluded] using hp

theorem root_eq_one_of_check {k : ℕ} (hc : check k (2*k-1)=true)
    (w : List ℕ) (hlen : w.length=k) (hpos : ∀ a∈w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    cycleRoot w=1 := by
  by_contra hroot
  have hs := (cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot).2
  have hb : w.sum≤2*k-1 := by omega
  have hw := mem_words_of_bounds w k (2*k-1) hlen hpos hb
  have hc' := check_sound hc hw
  have hcast := cycleDenominatorNat_cast w hd
  have hnat : 0<cycleDenominatorNat w := by omega
  rcases hc' with hz|hnot
  · omega
  · exact hnot ((cycleRoot_den_eq_one_iff_dvd w hd).mp hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem check_five : check 5 9=true := by decide

theorem root_length_five (w : List ℕ) (hlen : w.length=5)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    cycleRoot w=1 :=
  root_eq_one_of_check check_five w hlen hpos hd hi

#print axioms mem_words_iff
#print axioms check_five
#print axioms root_length_five


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem check_six : check 6 11=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem check_seven : check 7 13=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem check_eight : check 8 15=true := by decide

theorem root_length_six (w : List ℕ) (hlen : w.length=6)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    cycleRoot w=1 :=
  root_eq_one_of_check check_six w hlen hpos hd hi

theorem root_length_seven (w : List ℕ) (hlen : w.length=7)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    cycleRoot w=1 :=
  root_eq_one_of_check check_seven w hlen hpos hd hi

theorem root_length_eight (w : List ℕ) (hlen : w.length=8)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    cycleRoot w=1 :=
  root_eq_one_of_check check_eight w hlen hpos hd hi

theorem root_length_le_four (w : List ℕ) (hlen : w.length≤4)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    cycleRoot w=1 := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, v⟩⟩⟩⟩
  · simp [cycleDenominator] at hd
  · exact cycleRoot_singleton_den_one a hd hi
  · exact cycleRoot_pair_den_one a b (hpos a (by simp)) (hpos b (by simp)) hd hi
  · exact cycleRoot_triple_den_one a b c (hpos a (by simp))
      (hpos b (by simp)) (hpos c (by simp)) hd hi
  · have hv : v=[] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at hlen
      omega
    subst v
    exact cycleRoot_four_den_one a b c d (hpos a (by simp))
      (hpos b (by simp)) (hpos c (by simp)) (hpos d (by simp)) hd hi

theorem root_length_le_eight (w : List ℕ) (hlen : w.length≤8)
    (hpos : ∀ a∈w,0<a) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    cycleRoot w=1 := by
  by_cases hfour : w.length≤4
  · exact root_length_le_four w hfour hpos hd hi
  · have hk : w.length=5 ∨ w.length=6 ∨ w.length=7 ∨ w.length=8 := by omega
    rcases hk with h|h|h|h
    · exact root_length_five w h hpos hd hi
    · exact root_length_six w h hpos hd hi
    · exact root_length_seven w h hpos hd hi
    · exact root_length_eight w h hpos hd hi

theorem integral_exclusion_of_length_ge_nine
    (hlong : ∀ w : List ℕ,9≤w.length → (∀ a∈w,0<a) → w.length<w.sum →
      w.sum<2*w.length → 0<cycleDenominator w → (cycleRoot w).den=1 → cycleRoot w=1) :
    IntegralCycleWordExclusion := by
  intro w _ hpos hd hi
  by_cases hshort : w.length≤8
  · exact root_length_le_eight w hshort hpos hd hi
  · by_contra hroot
    obtain ⟨hlo,hhi⟩ := cycleWord_sum_range_of_nontrivial_integral_root hd hi hroot
    exact hroot (hlong w (by omega) hpos hlo hhi hd hi)

#print axioms check_six
#print axioms check_seven
#print axioms check_eight
#print axioms root_length_le_eight
#print axioms integral_exclusion_of_length_ge_nine

end CollatzConjecture.FiniteCycleWords
