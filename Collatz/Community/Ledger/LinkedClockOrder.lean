import Collatz.Community.Ledger.ShortLagAdvantage
import Collatz.Community.Ledger.ParityGainSum
import Collatz.Community.Ledger.ShiftedForkComparison

/-!
Use C9's power separation for two arbitrary dates on a linked path.
Past the initial floor the origin of the clock window can be anywhere.
The conclusions below use C4's two-visitor alternative and provide an
endpoint multiplicity bound for the C8 late descent work.
-/
namespace CollatzConjecture.LinkedClockOrder
open Function Finset CommonContinuation ShortLagAdvantage ParityGainSum
open FirstVisitThird ShiftedForkComparison Q5InversePrefix
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

theorem segment {n x d : ℕ} (hn : 2^20 ≤ n) (hno : ¬MeetsSmaller n)
    (hx : Linked n x) (hd : 0 < d) (hl : d ≤ 1538) :
    (gain d x < 1 ∧ shortcutStep^[d] x < x) ∨
    (1 ≤ gain d x ∧ x < shortcutStep^[d] x) := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx.1
  have hg := gain_pos d x
  rcases lt_or_ge (gain d x) 1 with ht|ht
  · refine Or.inl ⟨ht,?_⟩
    have hc : (3:ℝ)^shortcutOddCount d x < 2^d * 3^0 := by
      rw [gain_formula,div_lt_iff₀ (by positivity),one_mul] at ht
      simpa using ht
    have hc' : gain d x * CommonContinuation.rate n ^ d < 1 := by
      have hb := shorter hn hl hd hc
      rw [gain_formula,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
      simpa using hb
    have ht' : (shortcutStep^[d] x:ℝ) < x := by
      rw [←price_mul]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (relative (by omega) hx hno d) hg.le)
      rw [mul_assoc,mul_comm _ (gain d x)]
      simpa using mul_lt_mul_of_pos_left hc' hp
    exact_mod_cast ht'
  · refine Or.inr ⟨ht,?_⟩
    have hw : 0 < weight d x := by
      unfold weight
      exact sum_pos (fun i _ => one_div_pos.mpr (gain_pos i x))
        ⟨0,mem_range.mpr hd⟩
    have hs : (x:ℝ) < shortcutStep^[d] x := by
      have he := exact_sum d x
      have hf := mul_le_mul_of_nonneg_right ht
        (show 0 ≤ (4*(x:ℝ)+1+weight d x) by positivity)
      linarith only [hf,hw,he]
    exact_mod_cast hs

/-- Any sliding clock window of width at most 1538 has the exact order
of the corresponding gains. Its distance from the start is unrestricted. -/
theorem pair_order {n x i j : ℕ} (hn : 2^20 ≤ n) (hno : ¬MeetsSmaller n)
    (hx : Linked n x) (hij : i < j) (hgap : j ≤ i+1538) :
    (gain j x < gain i x ∧ shortcutStep^[j] x < shortcutStep^[i] x) ∨
    (gain i x ≤ gain j x ∧ shortcutStep^[i] x < shortcutStep^[j] x) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have he : gain (i+d) x = gain i x * gain d (shortcutStep^[i] x) := by
    rw [gain,gain,gain,shortcutSlope_add,Nat.cast_mul,pow_add,div_mul_div_comm]
  rw [he,Nat.add_comm i d,iterate_add_apply]
  rcases segment hn hno (hx.future i) (show 0 < d by omega) (by omega) with ⟨h,t⟩|⟨h,t⟩
  · exact Or.inl ⟨by simpa using mul_lt_mul_of_pos_left h (gain_pos i x),t⟩
  · exact Or.inr ⟨by simpa using mul_le_mul_of_nonneg_left h (gain_pos i x).le,t⟩

theorem no_short_return {n x i j : ℕ} (hn : 2^20 ≤ n) (hno : ¬MeetsSmaller n)
    (hx : Linked n x) (hij : i < j) (hgap : j ≤ i+1538) :
    shortcutStep^[i] x ≠ shortcutStep^[j] x := by
  rcases pair_order hn hno hx hij hgap with h|h
  · exact h.2.ne'
  · exact h.2.ne

/-- Two surviving starts cannot use the same endpoint. Each individual
start cannot reuse it within 1538 ticks. The window origin can depend on n. -/
theorem endpoint {n m i j : ℕ} (hn : 2^20 ≤ n) (hno : ¬MeetsSmaller n)
    (hm : 2^20 ≤ m) (hmo : ¬MeetsSmaller m)
    (he : shortcutStep^[i] n = shortcutStep^[j] m)
    (hgap : n=m → j ≤ i+1538 ∧ i ≤ j+1538) : n=m ∧ i=j := by
  have h1 : n ≤ m := (show Linked n m from ⟨by omega,i,j,he⟩).floor hno
  have h2 : m ≤ n := (show Linked m n from ⟨by omega,j,i,he.symm⟩).floor hmo
  have eq := le_antisymm h1 h2
  refine ⟨eq,?_⟩
  obtain ⟨ha,hb⟩ := hgap eq
  subst m
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (no_short_return hn hno (self (by omega)) h ha he)
  · exact h
  · exact False.elim (no_short_return hn hno (self (by omega)) h hb he.symm)

theorem automatic {n h : ℕ} (hn : 2^20 ≤ n) (hno : ¬MeetsSmaller n)
    (hh : h ≤ 1540) : SimpleInside n h := by
  intro i hi j hj he
  have h1 := mem_range.mp hi
  have h2 := mem_range.mp hj
  have hc := endpoint hn hno hn hno (i:=i+1) (j:=j+1) he (by omega)
  exact Nat.succ.inj hc.2

/-- Each surviving (source,date) pair spends a different endpoint.
S and the date sets can be selected in any way, even adaptively. -/
theorem capacity (S V : Finset ℕ) (D : ℕ → Finset ℕ)
    (hs : ∀ n ∈ S, 2^20 ≤ n ∧ ¬MeetsSmaller n)
    (hd : ∀ n ∈ S, ∀ i ∈ D n, ∀ j ∈ D n, j ≤ i+1538)
    (hv : ∀ n ∈ S, ∀ i ∈ D n, shortcutStep^[i] n ∈ V) :
    (∑ n ∈ S, (D n).card) ≤ V.card := by
  rw [← Finset.card_sigma]
  apply card_le_card_of_injOn (fun p : Σ _n : ℕ, ℕ => shortcutStep^[p.2] p.1)
  · rintro ⟨n,i⟩ h
    obtain ⟨hn,hi⟩ := mem_sigma.mp h
    exact hv n hn i hi
  · rintro ⟨n,i⟩ hi ⟨m,j⟩ hj he
    obtain ⟨hn,hi⟩ := mem_sigma.mp hi
    obtain ⟨hm,hj⟩ := mem_sigma.mp hj
    have heq : shortcutStep^[i] n = shortcutStep^[j] m := he
    have ha := hs n hn
    have hb := hs m hm
    obtain ⟨rfl,rfl⟩ := endpoint ha.1 ha.2 hb.1 hb.2 heq (by
      intro eq
      subst m
      exact ⟨hd n hn i hi j hj,hd n hn j hj i hi⟩)
    rfl

/-- An adjacent-window extension, even when some clocks are past 1540.
Only a partition into windows of small diameter is needed. -/
theorem many_windows (S V : Finset ℕ) (D : ℕ → ℕ → Finset ℕ) (W : Finset ℕ)
    (hs : ∀ n ∈ S, 2^20 ≤ n ∧ ¬MeetsSmaller n)
    (hd : ∀ w ∈ W, ∀ n ∈ S, ∀ i ∈ D w n, ∀ j ∈ D w n, j ≤ i+1538)
    (hv : ∀ w ∈ W, ∀ n ∈ S, ∀ i ∈ D w n, shortcutStep^[i] n ∈ V) :
    (∑ w ∈ W, ∑ n ∈ S, (D w n).card) ≤ W.card * V.card := by
  simpa using sum_le_sum (s:=W) (fun w hw => capacity S V (D w) hs (hd w hw) (hv w hw))

/-- The floor already eliminates all repeats needed for the short application. -/
theorem either_short {n h x v : ℕ} (u w : List Bool)
    (hn : 3*2^69 ≤ n) (hh : h ≤ 1540)
    (hx : shortcutStep^[h] n = x) (hv : x=2*v+1)
    (hu : Fits u v) (hw : Fits w (3*x+2))
    (hp : 2*2^u.length*3^shortcutOddCount h n ≤ 3*2^h*mul3 u)
    (hq : 4*2^w.length*3^shortcutOddCount h n ≤ 2^h*mul3 w) :
    MeetsSmaller n := by
  by_contra hno
  exact hno (either_word u w hn (automatic (by omega) hno hh) hx hv hu hw hp hq)

theorem even_tail_short {n i d : ℕ} (hn : 3*2^69 ≤ n)
    (hh : i+1+2*d ≤ 1540) (ho : ¬Even (shortcutStep^[i] n))
    (he : ∀ j < 2*d, Even (shortcutStep^[i+1+j] n))
    (hg : 8*3^shortcutOddCount (i+1+2*d) n ≤ 9*2^(i+1+2*d)) :
    MeetsSmaller n := by
  by_contra hno
  exact hno (even_tail hn (automatic (by omega) hno hh) ho he hg)

#print axioms pair_order
#print axioms no_short_return
#print axioms endpoint
#print axioms capacity
#print axioms many_windows
#print axioms automatic
#print axioms either_short
#print axioms even_tail_short
end
end CollatzConjecture.LinkedClockOrder
