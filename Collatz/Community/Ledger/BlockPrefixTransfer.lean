import Collatz.Community.Ledger.RepeatedBlockInverse

/- Pull an inverse block through an arbitrary stretch of the actual path.
   The ternary divisibility both pays for the inverse and makes the
   translated stretch legal. There is no assumed second trajectory. -/
namespace CollatzConjecture.RepeatedBlockInverse.Block
open Function Finset CommonContinuation ReciprocalGainTransfer ExactArrival ArrivalCapacity
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (w : Block)

private theorem gap {x z : ℕ} (hf : w.a*w.F z = w.b*w.F x) :
    w.a*z + w.F x = w.a*x := by
  have h := congrArg (· * w.c) (Nat.sub_add_cancel w.growth.le)
  have hz : w.a*z + w.c = w.b*x := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt w.growth)
    unfold F at hf
    linarith only [hf,h]
  linarith only [hz,w.balance x]

private theorem stay_zero (l : ℕ) : shortcutStep^[l] 0=0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply',ih]; rfl

/-- Exact displacement and clocks. The smaller starting point has the same
    low l binary digits and follows the same l initial parities. -/
theorem transfer {p l q : ℕ} (hp : 0 < p)
    (e : w.F (shortcutStep^[l] p) = w.a * shortcutSlope l p * q) :
    0 < q ∧ ∃ m : ℕ, 0 < m ∧ m+2^l*q=p ∧
      shortcutStep^[l+w.d] m = shortcutStep^[l] p ∧
      shortcutSlope (l+w.d) m = shortcutSlope l p * w.a := by
  let x := shortcutStep^[l] p
  have hx : 0 < x := positive_iter hp l
  have hd : w.a ∣ w.F x := ⟨shortcutSlope l p*q, by rw [← mul_assoc]; exact e⟩
  obtain ⟨z,hz,he,hs,hf⟩ := w.back hx hd
  have hq : 0 < q := by
    have hpos : 0 < w.F x := lt_of_le_of_lt (Nat.zero_le _) (w.mono hx)
    by_contra! h
    rw [show q=0 by omega,mul_zero] at e
    exact hpos.ne' e
  have hsub : z + shortcutSlope l p*q = x := by
    apply Nat.eq_of_mul_eq_mul_left w.pa
    rw [mul_add,← mul_assoc,← e]
    exact w.gap hf
  have hcap : shortcutSlope l p*q ≤ shortcutStep^[l] p := by
    change shortcutSlope l p*q ≤ x
    omega
  have hle : 2^l*q ≤ p :=
    Nat.le_of_not_gt fun h => (not_lt_of_ge hcap)
      ((shortcutIterate_lt_slope_mul_iff l p q).mpr h)
  obtain ⟨ha,hb⟩ := shortcutIterate_sub_pow_block l p q hcap
  have hstep : shortcutStep^[l] (p - 2^l*q) = z :=
    hb.trans (Nat.sub_eq_of_eq_add hsub.symm)
  refine ⟨hq,_,?_,Nat.sub_add_cancel hle,?_,?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,stay_zero] at hstep
    exact hz.ne hstep
  · rw [add_comm,iterate_add_apply,hstep,he]
  · rw [shortcutSlope_add,ha,hstep,hs]

/-- A displacement that pays the entire excess at phase j forces a real
    smaller predecessor, even when the segment begins late. -/
theorem smaller_shift {n j l q : ℕ} (hn : 0 < n)
    (e : w.F (shortcutStep^[l] (shortcutStep^[j] n)) =
        w.a * shortcutSlope l (shortcutStep^[j] n) * q)
    (pay : shortcutStep^[j] n < n + 2^l*q) : MeetsSmaller n := by
  obtain ⟨_,m,hm,em,he,_⟩ := w.transfer (positive_iter hn j) e
  by_contra hno
  have hl : Linked n m :=
    ⟨hm,l+j,l+w.d,by rw [iterate_add_apply,he]⟩
  have := hl.floor hno
  omega

/-- On the initial segment there is no gain threshold beyond a>b. -/
theorem smaller_prefix {n l : ℕ} (hn : 0 < n)
    (hd : w.a * shortcutSlope l n ∣ w.F (shortcutStep^[l] n)) :
    MeetsSmaller n := by
  obtain ⟨q,hq⟩ := hd
  have hp := (w.transfer hn hq).1
  exact w.smaller_shift (j:=0) (l:=l) (q:=q) hn hq
    (by simp only [iterate_zero_apply]; exact Nat.lt_add_of_pos_right (by positivity))

/-- At any winning visit, copying the stretch reduces the comparison to
    the gain at the start of that stretch. Equality compares source sizes. -/
theorem winning {y j l q : ℕ} (hy : 0 < y) (hw : Wins y (l+j))
    (e : w.F (shortcutStep^[l] (shortcutStep^[j] y)) =
        w.a * shortcutSlope l (shortcutStep^[j] y) * q) :
    w.a * 2^j ≤ shortcutSlope j y * w.b ∧
    (shortcutSlope j y * w.b ≤ w.a * 2^j → y+2^l*q ≤ shortcutStep^[j] y) := by
  obtain ⟨_,m,hm,em,he,hs⟩ := w.transfer (positive_iter hy j) e
  have h := hw _ le_rfl m (l+w.d) hm (by rw [iterate_add_apply,he])
  have hg : shortcutSlope (l+j) y = shortcutSlope j y * shortcutSlope l (shortcutStep^[j] y) := by
    rw [Nat.add_comm l j,shortcutSlope_add]
  have hel := h.1
  rw [gain,gain,hs,hg,div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_add] at hel
  norm_cast at hel
  constructor
  · apply Nat.le_of_mul_le_mul_left _
      (Nat.mul_pos (shortcutSlope_pos l (shortcutStep^[j] y)) (show 0 < 2^l by positivity))
    unfold b
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hel
  intro hrev
  have hb : gain (l+j) y ≤ gain (l+w.d) m := by
    rw [gain,gain,hs,hg,div_le_div_iff₀ (by positivity) (by positivity),pow_add,pow_add]
    unfold b at hrev
    norm_cast
    simpa only [mul_assoc,mul_left_comm,mul_comm] using
      Nat.mul_le_mul_left (shortcutSlope l (shortcutStep^[j] y) * 2^l) hrev
  have := h.2 hb
  omega

/-- A nonrepeating counterexample below 2^71 would have one fixed source
    satisfying these arithmetic inequalities simultaneously at all cuts. -/
theorem obstruction71 {n : ℕ} (hn : 1 < n) (hu : n < 2^71) (hno : ¬ MeetsSmaller n)
    (hi : Injective (fun i : ℕ => shortcutStep^[i] n)) :
    ∃ y ∈ Ico n (2^73), Linked n y ∧ ∀ (v : Block) (j l q : ℕ),
      v.F (shortcutStep^[l+j] y) = v.a * shortcutSlope l (shortcutStep^[j] y) * q →
      v.a * 2^j ≤ shortcutSlope j y * v.b ∧
      (shortcutSlope j y * v.b ≤ v.a * 2^j → y+2^l*q ≤ shortcutStep^[j] y) := by
  obtain ⟨y,hy,hl⟩ := permanent71 hn hu hno hi
  refine ⟨y,hy,(hl 0).1,?_⟩
  intro v j l q e
  rw [iterate_add_apply] at e
  exact v.winning (hl 0).1.1 (hl (l+j)).2.1 e

/-- A finite, variable-horizon version. Each source can use its own
    block and its own cut, including a cut paying by equality of gain. -/
theorem force_shift71 {n K : ℕ} (hn : 1 < n) (hu : n < 2^71) (L : ℕ → ℕ)
    (hi : Set.InjOn (fun i => shortcutStep^[i] n) ↑(range K))
    (hk : (∑ y ∈ Ico n (2^73), L y) < K)
    (hits : ∀ y ∈ Ico n (2^73), Linked n y →
      ∃ (v : Block) (j l q : ℕ), l+j ≤ L y ∧
        v.F (shortcutStep^[l+j] y) = v.a * shortcutSlope l (shortcutStep^[j] y) * q ∧
        (shortcutSlope j y * v.b < v.a * 2^j ∨
          (shortcutSlope j y * v.b ≤ v.a * 2^j ∧ shortcutStep^[j] y < y+2^l*q))) :
    MeetsSmaller n := by
  apply force71 hn hu L hi hk
  intro y hy hl
  obtain ⟨v,j,l,q,ht,e,hg⟩ := hits y hy hl.1
  rw [iterate_add_apply] at e
  obtain ⟨ha,hb⟩ := v.winning hl.1.1 (hl.2.1.shorten ht) e
  exact hg.elim (not_lt_of_ge ha) (fun h => not_lt_of_ge (hb h.1) h.2)

#print axioms obstruction71
#print axioms force_shift71
#print axioms transfer
#print axioms smaller_shift
#print axioms smaller_prefix
#print axioms winning
end CollatzConjecture.RepeatedBlockInverse.Block
