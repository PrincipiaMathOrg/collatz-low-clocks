import Collatz.Community.Ledger.TernaryVisitForcing
import Collatz.Community.Ledger.LongVisitorDetour
import Collatz.Community.Ledger.NineteenGains

/-!
At the 101-step horizon the original component minimum either wins at
every prefix, or one of at most two explicit neighbours wins all along
an extraordinarily long detour. All visitor clocks are allowed.
-/
namespace CollatzConjecture.TwoNeighborWinners
open Function Finset CommonContinuation ExactArrival LongClockLattice
open LongClockDescent LongVisitorDetour AsymmetricRivalGap RivalReciprocal
open ReciprocalGainTransfer
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
noncomputable section

/-- Residue restrictions on any linked start sufficiently close to n.
The two inverse gains are 3/2 and 9/8. -/
theorem residues {n y : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n)
    (hl : Linked n y) (hy : y ≤ n+18) : y%3 ≠ 2 ∧ y%9 ≠ 4 := by
  have test (a b : ℕ) (ha : 0 < a) (hd : 3^a ∣ 2^b*y+1) : 3^a*n ≤ 2^(a+b)*y := by
    obtain ⟨m,hm,he,hk⟩ := TernaryVisitForcing.visitor y a b hl.1 ha hd
    have hnm := (hl.join (show Linked y m from ⟨hm,0,a+b,he.symm⟩)).floor hno
    have h := shortcutSlope_mul_le_shortcutIterate (a+b) m
    rw [shortcutSlope_eq_three_pow,hk,he] at h
    exact (Nat.mul_le_mul_left _ hnm).trans h
  constructor
  · intro he
    have hx := test 1 0 (by omega) (by norm_num; omega)
    norm_num at hx
    omega
  · intro he
    have hx := test 2 1 (by omega) (by norm_num; omega)
    norm_num at hx
    omega

/-- The admissible offsets are 4 or 12 on the 0 mod 3 branch and
8 or 12 on the 1 mod 3 branch. A mod 9 test can leave only one. -/
def Neighbor (n m : ℕ) : Prop :=
  (m=n+4 ∧ (n%9=3 ∨ n%9=6)) ∨
  (m=n+8 ∧ (n%9=1 ∨ n%9=7)) ∨
  (m=n+12 ∧ (n%3=0 ∨ n%9=7))

theorem gain_floor {n : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n) (i : ℕ)
    (hi : i<101) : 1 ≤ gain i n := by
  have hs := self (show 0 < n by omega)
  have ha : Above n i n := ⟨le_rfl, fun t _ => (hs.future t).floor hno⟩
  have hb : Budget n i := by unfold Budget; omega
  by_contra! hg
  have hg' : gain i n < gain 0 n := by simpa [gain,shortcutSlope] using hg
  have hw : 101 < width := by unfold width; norm_num
  have h := lower (j:=0) hb ha (by omega) (by omega) (m:=shortcutStep^[i] n) rfl
    (by rw [zero,← zero n]; exact (gain_order (by omega) (by omega)).mp hg')
  exact (not_lt_of_ge ((hs.future i).floor hno)) h

theorem candidate {n m h j : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n)
    (hh : h ≤ 101) (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) :
    Neighbor n m ∧ h+lag101 ≤ j ∧
    28641170620168673833+h < (high n m j (10^18)).card := by
  obtain ⟨hd,⟨t,ht,h4,htm⟩,_⟩ := detour hn hno hh hm he hg
  have hu : ParityGainSum.weight h n < 669/10 := by
    apply lt_of_le_of_lt _ (NineteenGains.whole (gain_floor hn hno))
    exact sum_le_sum_of_subset_of_nonneg (range_mono hh)
      (fun i _ _ => (one_div_pos.mpr (gain_pos i n)).le)
  have hj : 9 ≤ j := by unfold lag101 at hd; omega
  have hv := NineteenGains.unavoidable m j hj
  have hx := cheaper he hg
  have hlt : m < n+16 := by
    exact_mod_cast (show (m:ℝ) < (n:ℝ)+16 by linarith only [hu,hv,hx])
  have hbase := residues hn hno (self (by omega : 0 < n)) (by omega)
  have hstep := residues hn hno (show Linked n m from ⟨hm,h,j,he⟩) (by omega)
  have h4' : (n:ℝ)+4 ≤ m := by exact_mod_cast (show n+4 ≤ m by omega)
  have hb : ParityGainSum.weight j m < (51:ℕ) := by
    push_cast
    linarith only [hu,hx,h4']
  have hc := many (show 0 < n by omega) (show n ≤ m by omega) (show 0 < (10:ℕ)^18 by norm_num) hb
  refine ⟨?_,hd,?_⟩
  · unfold Neighbor
    have ht3 : t=1 ∨ t=2 ∨ t=3 := by omega
    rcases ht3 with rfl|rfl|rfl <;> omega
  · unfold lag101 at hd
    omega

/-- A winning trajectory cannot repeat even once, including at its endpoint. -/
theorem simple {m j : ℕ} (hm : 0 < m) (hw : Wins m j) :
    Set.InjOn (fun i => shortcutStep^[i] m) ↑(range (j+1)) := by
  have sep {a b : ℕ} (hab : a < b) (hb : b ≤ j)
      (he : shortcutStep^[a] m = shortcutStep^[b] m) : False := by
    have hg := (hw b hb m a hm he.symm).1
    have hl : ParityGainSum.weight a m < ParityGainSum.weight b m := by
      have h1 : ParityGainSum.weight a m < ParityGainSum.weight (a+1) m := by
        rw [ParityGainSum.weight,ParityGainSum.weight,sum_range_succ]
        exact lt_add_of_pos_right _ (one_div_pos.mpr (gain_pos _ _))
      apply h1.trans_le
      exact sum_le_sum_of_subset_of_nonneg (range_mono hab)
        (fun i _ _ => (one_div_pos.mpr (gain_pos i m)).le)
    have e := ParityGainSum.exact_sum a m
    rw [he,ParityGainSum.exact_sum] at e
    have hz := nonnegative a m
    have hlt := mul_lt_mul_of_pos_left (add_lt_add_right hl (4*(m:ℝ)+1)) (gain_pos b m)
    rw [e] at hlt
    exact not_lt_of_ge (mul_le_mul_of_nonneg_right hg (by positivity)) hlt
  intro a ha b hb he
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  rcases lt_trichotomy a b with h|h|h
  · exact (sep h (by omega) he).elim
  · exact h
  · exact (sep h (by omega) he.symm).elim

def peaks (n m j : ℕ) :=
  (high n m j (10^18)).image (fun i => shortcutStep^[i] m)

/-- The conclusion counts distinct actual values above 10^18 n. -/
theorem alternative {n : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n) :
    Wins n 101 ∨ ∃ m j : ℕ, Neighbor n m ∧ Wins m j ∧ lag101 ≤ j ∧
      28641170620168673833 < (peaks n m j).card ∧
      ∃ i ≤ 101, shortcutStep^[i] n = shortcutStep^[j] m ∧ gain i n < gain j m := by
  by_cases hw : Wins n 101
  · exact Or.inl hw
  obtain ⟨i,hi,m,j,hm,he,hg,hwin⟩ := better (by omega) hno hw
  obtain ⟨hc,hd,hp⟩ := candidate hn hno hi hm he hg
  refine Or.inr ⟨m,j,hc,hwin,by omega,?_,i,hi,he,hg⟩
  have hs : (high n m j (10^18)) ⊆ range (j+1) :=
    (filter_subset _ _).trans (range_mono (by omega))
  rw [peaks,card_image_of_injOn ((simple hm hwin).mono hs)]
  omega

theorem wins_of_neighbor_drops {n : ℕ} (hn : 2^70 ≤ n) (hno : ¬MeetsSmaller n)
    (hdrop : ∀ m, Neighbor n m → ∃ i ≤ lag101, shortcutStep^[i] m < m) : Wins n 101 := by
  rcases alternative hn hno with hw|⟨m,j,hc,hwin,hj,_⟩
  · exact hw
  obtain ⟨i,hi,hd⟩ := hdrop m hc
  have hm : 0 < m := by omega
  have hg := (hwin i (hi.trans hj) _ 0 (positive_iter hm i) rfl).1
  have hg' : 1 ≤ gain i m := by simpa [gain,shortcutSlope] using hg
  have h : (m:ℝ) ≤ shortcutStep^[i] m := by
    rw [← price_mul]
    exact (start_le _ _).trans (le_mul_of_one_le_right
      ((Nat.cast_nonneg m).trans (start_le _ _)) hg')
  exact False.elim (not_lt_of_ge (by exact_mod_cast h : m ≤ shortcutStep^[i] m) hd)

#print axioms residues
#print axioms candidate
#print axioms simple
#print axioms alternative
#print axioms wins_of_neighbor_drops
end
end CollatzConjecture.TwoNeighborWinners
