import Collatz.Community.Ledger.TriplingOneFamilySparseRequests
import Collatz.Community.Ledger.TriplingProfile214TowerSlice
import Collatz.Community.Ledger.TriplingProfile214TowerExclusion

/-! Fixed-height Mersenne lifts of the (2;1,4) row (part think-21c87446bb51, worker w21c8 for
@erichou, Fable 5.2; findings n-df1e4fe9a2). For every height `h ≥ 77` the lower arm of the
parent `B = 10+144k`, `243k+17 = 2^h*w`, is affordable at `K = 196609` by its clock-81 exit.
On the lifts `3^(h+2)*w+1 = 2^(j+1)` the upper arm reaches the pure power `3^j-1`, so under
the original Below the parent's comparison is the single label `P (3^j-1) ↔ P 1`, equally
`P (2^j-1) ↔ P 1`. No Step and no descent is proved. Sparse membership of the lift is a hypothesis of
`lift_comparison` and is proved through registry row 0 in `lift_sparse`. -/
namespace CollatzConjecture.TriplingFixedHeightMersenneLifts

open Function TriplingOneFamilySparseRequests

theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => exact (hp n).trans (ih (shortcutStep n))

/-- Lower arm at every height `h ≥ 77` and every cofactor: the clock-81 exit. -/
theorem lower_exit (k h w : ℕ) (hh : 77≤h) (hX : 243*k+17=2^h*w) :
    shortcutStep^[81] (10+144*k) = 1+3^37*2^(h-77)*w := by
  have e : 3+2*37+(h-77)=h := by omega
  have key := TriplingProfile214TowerSlice.parent_exit 37 (h-77) w k (by rw [e]; exact hX)
  exact key

/-- The price of that exit at `K = 196609`, with `v = 2^(h-77)*w`. -/
theorem lower_price (k v : ℕ) (hv : 0<v) (hX : 243*k+17=2^77*v) :
    196609*(1+3^37*v) ≤ 10+144*k := by
  have p2 : (2:ℕ)^77 = 151115727451828646838272 := by norm_num
  have p3 : (3:ℕ)^37 = 450283905890997363 := by norm_num
  rw [p2] at hX
  rw [p3]
  have one : 1≤v := hv
  linarith

/-- The lower arm is affordable at the parent itself for every height `h ≥ 77`. -/
theorem lower_cheap (k h w : ℕ) (hh : 77≤h) (hw : 0<w) (hX : 243*k+17=2^h*w) :
    0<shortcutStep^[81] (10+144*k) ∧
      196609*shortcutStep^[81] (10+144*k) ≤ 10+144*k := by
  rw [lower_exit k h w hh hX]
  have split : 2^h*w = 2^77*(2^(h-77)*w) := by
    rw [← mul_assoc,← pow_add]
    have e : 77+(h-77)=h := by omega
    rw [e]
  have pos : 0<2^(h-77)*w := by positivity
  have price := lower_price k (2^(h-77)*w) pos (hX.trans split)
  have assoc : 3^37*2^(h-77)*w = 3^37*(2^(h-77)*w) := by ring
  rw [assoc]
  exact ⟨by positivity,price⟩

/-- Upper arm of a fixed-height lift. If `3^(h+2)*w+1 = 2^(j+1)` then the upper arm climbs
the tower of height `h+2`, halves once to the Mersenne number `2^j-1`, and climbs its tower
to the pure power `3^j-1`. -/
theorem lift_upper_exit (k h w j : ℕ) (hw : 0<w) (hX : 243*k+17=2^h*w)
    (hlift : 3^(h+2)*w+1=2^(j+1)) :
    shortcutStep^[h+4+1+j] (89+1296*k) = 3^j-1 := by
  have split : h+4+1+j = j+(1+(h+2+2)) := by omega
  rw [split,iterate_add_apply,iterate_add_apply,
    TriplingProfile214TowerExclusion.child_orbit k h w (h+2) hX hw le_rfl]
  have top : 3^(h+2)*2^(h+2-(h+2))*w-1 = 2*(2^j-1) := by
    rw [Nat.sub_self,pow_zero,mul_one]
    have two : 2^(j+1) = 2*2^j := by ring
    have one : 1≤2^j := Nat.one_le_two_pow
    rw [two] at hlift
    generalize 3^(h+2)*w = A at hlift ⊢
    generalize 2^j = p at hlift one ⊢
    omega
  rw [top,TriplingProfile214TowerExclusion.step_even (2^j-1)]
  have unit : 2^j-1 = 2^j*1-1 := by rw [mul_one]
  rw [unit,adaptive_odd_shift j 1 Nat.one_pos,mul_one]

/-- The Mersenne number `2^j-1` and the pure power `3^j-1` carry the same label. -/
theorem mersenne_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    P (2^j-1) ↔ P (3^j-1) := by
  have lab := label hp j (2^j*1-1)
  rw [adaptive_odd_shift j 1 Nat.one_pos,mul_one,mul_one] at lab
  exact lab

/-- Exact comparison on the fixed-height lifts, for every height `h ≥ 77`, every exponent `j`
and every shortcut-invariant label, under the ORIGINAL Below of the sparse rank at
`K = 196609`. The parent's comparison is the single label of the pure power `3^j-1`.
Sparse membership of the parent is a hypothesis here. -/
theorem lift_comparison {fuel : ℕ → ℕ} {rays : List RequestRay}
    (raw : SourceRule rays) (bounds : RayBounds rays 196609)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k h w j : ℕ)
    (hh : 77≤h) (hw : 0<w) (hX : 243*k+17=2^h*w) (hlift : 3^(h+2)*w+1=2^(j+1))
    (hit : sparse fuel rays (10+144*k)=true)
    (below : TriplingAgreementBelowWith (rank fuel rays 196609) P (10+144*k)) :
    Q P (10+144*k) ↔ (P (3^j-1) ↔ P 1) := by
  obtain ⟨pos,le⟩ := lower_cheap k h w hh hw hX
  have cash : 196609*shortcutStep^[81] (10+144*k) ≤ rank fuel rays 196609 (10+144*k) := by
    rw [rank_at_sparse hit]
    exact le
  have lo : P (10+144*k) ↔ P 1 :=
    (label hp 81 (10+144*k)).trans (interval raw bounds hp below pos cash)
  have e9 : 9*(10+144*k)-1 = 89+1296*k := by omega
  have hi : P (9*(10+144*k)-1) ↔ P (3^j-1) := by
    have lab := label hp (h+4+1+j) (89+1296*k)
    rw [lift_upper_exit k h w j hw hX hlift] at lab
    rw [e9]
    exact lab
  constructor
  · intro q
    exact hi.symm.trans (q.symm.trans lo)
  · intro r
    exact lo.trans (r.symm.trans hi.symm)

/-- The same comparison stated on the Mersenne number `2^j-1`. -/
theorem lift_comparison_mersenne {fuel : ℕ → ℕ} {rays : List RequestRay}
    (raw : SourceRule rays) (bounds : RayBounds rays 196609)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k h w j : ℕ)
    (hh : 77≤h) (hw : 0<w) (hX : 243*k+17=2^h*w) (hlift : 3^(h+2)*w+1=2^(j+1))
    (hit : sparse fuel rays (10+144*k)=true)
    (below : TriplingAgreementBelowWith (rank fuel rays 196609) P (10+144*k)) :
    Q P (10+144*k) ↔ (P (2^j-1) ↔ P 1) := by
  rw [lift_comparison raw bounds hp k h w j hh hw hX hlift hit below]
  constructor
  · intro r
    exact (mersenne_label hp j).trans r
  · intro r
    exact (mersenne_label hp j).symm.trans r

/-! ### Sparse membership of the lifts through registry row 0 -/

/-- Registry row 0 of the paper request table: source `615+576u`, parent `154+144u`. -/
def rowZero : RequestRay := ⟨615,576,154,144⟩

theorem drops_false (n : ℕ) :
    ∀ f x, (∀ i, i≤f → n≤ shortcutStep^[i] x) → drops n f x=false
  | 0, x, h => by
      have h0 : n≤x := h 0 le_rfl
      have no : ¬(0<x ∧ x<n) := by omega
      simp only [drops]
      exact decide_eq_false no
  | f+1, x, h => by
      have h0 : n≤x := h 0 (Nat.zero_le _)
      have no : ¬(0<x ∧ x<n) := by omega
      have rest := drops_false n f (shortcutStep x) (fun i hi => by
        have later := h (i+1) (by omega)
        rwa [iterate_succ_apply] at later)
      simp only [drops]
      rw [rest,decide_eq_false no]
      rfl

theorem pow_mix (a i : ℕ) (hi : i≤a) : 2^a ≤ 3^i*2^(a-i) := by
  calc 2^a = 2^i*2^(a-i) := by rw [← pow_add,Nat.add_sub_cancel' hi]
    _ ≤ 3^i*2^(a-i) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) i)

theorem source_one (k : ℕ) : shortcutStep^[1] (39+576*k) = 59+864*k := by
  have a := TriplingProfile214TowerExclusion.step_odd (19+288*k)
  have e : 39+576*k = 2*(19+288*k)+1 := by ring
  rw [e,a]
  ring

theorem source_two (k : ℕ) : shortcutStep^[2] (39+576*k) = 89+1296*k := by
  have split : shortcutStep^[2] (39+576*k) = shortcutStep^[1] (shortcutStep^[1] (39+576*k)) := rfl
  have b := TriplingProfile214TowerExclusion.step_odd (29+432*k)
  have e : 59+864*k = 2*(29+432*k)+1 := by ring
  rw [split,source_one,e,b]
  ring

/-- Every node of the second tower of a lift. -/
theorem lift_upper_node (k h w j i : ℕ) (hw : 0<w) (hX : 243*k+17=2^h*w)
    (hlift : 3^(h+2)*w+1=2^(j+1)) (hi : i≤j) :
    shortcutStep^[h+4+1+i] (89+1296*k) = 3^i*2^(j-i)*1-1 := by
  have split : h+4+1+i = i+(1+(h+2+2)) := by omega
  rw [split,iterate_add_apply,iterate_add_apply,
    TriplingProfile214TowerExclusion.child_orbit k h w (h+2) hX hw le_rfl]
  have top : 3^(h+2)*2^(h+2-(h+2))*w-1 = 2*(2^j-1) := by
    rw [Nat.sub_self,pow_zero,mul_one]
    have two : 2^(j+1) = 2*2^j := by ring
    have one : 1≤2^j := Nat.one_le_two_pow
    rw [two] at hlift
    generalize 3^(h+2)*w = A at hlift ⊢
    generalize 2^j = p at hlift one ⊢
    omega
  rw [top,TriplingProfile214TowerExclusion.step_even (2^j-1)]
  have unit : 2^j-1 = 2^j*1-1 := by rw [mul_one]
  rw [unit,TriplingProfile214TowerExclusion.climb j 1 i Nat.one_pos hi]

/-- The row-0 source of a lift never falls below itself during its first `h+j+7` steps. -/
theorem source_survives (k h w j : ℕ) (hw : 0<w) (hX : 243*k+17=2^h*w)
    (hlift : 3^(h+2)*w+1=2^(j+1)) :
    ∀ i, i≤h+j+7 → 39+576*k ≤ shortcutStep^[i] (39+576*k) := by
  intro i hi
  rcases Nat.lt_or_ge i 2 with small | big
  · rcases Nat.lt_or_ge i 1 with zero | one
    · have e : i=0 := by omega
      rw [e]
      exact le_rfl
    · have e : i=1 := by omega
      rw [e,source_one]
      omega
  · obtain ⟨m,rfl⟩ : ∃ m, i=m+2 := ⟨i-2,by omega⟩
    rw [iterate_add_apply,source_two]
    rcases Nat.lt_or_ge m 2 with small | big2
    · rcases Nat.lt_or_ge m 1 with zero | one
      · have e : m=0 := by omega
        rw [e]
        show 39+576*k ≤ 89+1296*k
        omega
      · have e : m=1 := by omega
        rw [e,TriplingProfile214TowerExclusion.child_one]
        omega
    · obtain ⟨q,rfl⟩ : ∃ q, m=q+2 := ⟨m-2,by omega⟩
      have four : 2^(h+2)*w = 4*(243*k+17) := by rw [hX]; ring
      rcases Nat.lt_or_ge (h+2) q with late | early
      · obtain ⟨r,rfl⟩ : ∃ r, q=h+3+r := ⟨q-(h+3),by omega⟩
        have hr : r≤j := by omega
        have idx : h+3+r+2 = h+4+1+r := by omega
        rw [idx,lift_upper_node k h w j r hw hX hlift hr]
        have mix := pow_mix j r hr
        have base : 2^h ≤ 3^h := Nat.pow_le_pow_left (by norm_num) h
        have nine : 3^(h+2)*w = 9*(3^h*w) := by ring
        have low : 2^h*w ≤ 3^h*w := Nat.mul_le_mul_right w base
        have two : 2^(j+1) = 2*2^j := by ring
        rw [two,nine] at hlift
        rw [← hX] at low
        rw [mul_one]
        generalize 3^r*2^(j-r) = V at mix ⊢
        generalize 2^j = p at mix hlift
        generalize 3^h*w = Z at hlift low
        omega
      · rw [TriplingProfile214TowerExclusion.child_orbit k h w q hX hw early]
        have mix := Nat.mul_le_mul_right w (pow_mix (h+2) q early)
        rw [four] at mix
        generalize 3^q*2^(h+2-q)*w = V at mix ⊢
        omega

/-- Binary length of the row-0 source of a lift. -/
theorem source_size (k h w j : ℕ) (hw : 0<w) (hX : 243*k+17=2^h*w)
    (hlift : 3^(h+2)*w+1=2^(j+1)) : Nat.size (39+576*k) ≤ h+j+7 := by
  apply Nat.size_le.mpr
  have e : 2^(h+j+7) = 64*(2^h*2^(j+1)) := by ring
  rw [e,← hlift]
  have grow : w ≤ 3^(h+2)*w+1 :=
    le_trans (Nat.le_mul_of_pos_left w (by positivity)) (Nat.le_succ _)
  have scale := Nat.mul_le_mul_left (2^h) grow
  rw [← hX] at scale
  generalize 2^h*(3^(h+2)*w+1) = Z at scale ⊢
  omega

/-- Every lift is a genuine member of the sparse set through registry row 0, for the
binary-length fuel and any request list that contains row 0. -/
theorem lift_sparse {rays : List RequestRay} (mem : rowZero∈rays) (k h w j : ℕ)
    (hk : 1≤k) (hw : 0<w) (hX : 243*k+17=2^h*w) (hlift : 3^(h+2)*w+1=2^(j+1)) :
    sparse Nat.size rays (10+144*k)=true := by
  have par : parent rowZero (k-1) = 10+144*k := by
    show 154+144*(k-1) = 10+144*k
    omega
  have src : source rowZero (k-1) = 39+576*k := by
    show 615+576*(k-1) = 39+576*k
    omega
  have stride : 0<rowZero.parentStride := by decide
  have profile : parent rowZero (k-1)%144=10 := by
    rw [par]
    omega
  have survives : drops (source rowZero (k-1)) (Nat.size (source rowZero (k-1)))
      (source rowZero (k-1))=false := by
    rw [src]
    apply drops_false
    intro i hi
    exact source_survives k h w j hw hX hlift i
      (le_trans hi (source_size k h w j hw hX hlift))
  have key := sparse_of_request (fuel := Nat.size) mem stride profile survives
  rw [par] at key
  exact key

/-- The comparison on the lifts with sparse membership discharged: the only inputs are the
two finite-certificate hypotheses and the presence of row 0 in the request list. -/
theorem lift_comparison_row_zero {rays : List RequestRay}
    (raw : SourceRule rays) (bounds : RayBounds rays 196609) (mem : rowZero∈rays)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k h w j : ℕ)
    (hh : 77≤h) (hk : 1≤k) (hw : 0<w) (hX : 243*k+17=2^h*w)
    (hlift : 3^(h+2)*w+1=2^(j+1))
    (below : TriplingAgreementBelowWith (rank Nat.size rays 196609) P (10+144*k)) :
    Q P (10+144*k) ↔ (P (2^j-1) ↔ P 1) :=
  lift_comparison_mersenne raw bounds hp k h w j hh hw hX hlift
    (lift_sparse mem k h w j hk hw hX hlift) below

#print axioms lower_cheap
#print axioms lift_upper_exit
#print axioms lift_comparison
#print axioms lift_comparison_mersenne
#print axioms lift_sparse
#print axioms lift_comparison_row_zero
end CollatzConjecture.TriplingFixedHeightMersenneLifts
