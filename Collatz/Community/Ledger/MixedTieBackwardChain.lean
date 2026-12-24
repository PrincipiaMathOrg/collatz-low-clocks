import Mathlib
import Collatz.Community.Ledger.MixedTiePairedCost
import Collatz.Ledger.HLPhaseCap

/-!
# (E) The backward chain of n-54e86f81fc: `Letters` for a unit-minimum chain

Setting: the minimum-price row `r : HLPhaseBudget.Row a b n d`, `Summable (vw n i₀)`, and the
second alternative of n-54e86f81fc on the tail from `i₀`: every *mixed* phase `i₀+k` (two odd
visitors at the minimum price `U_{i₀+k}` with different residues mod 3, nonunits allowed;
`Mixed`) has `F ≤ 7` at `k` and at `k+1` (`hmix`).

Result (`backward_chain`): there is a chain `X` of unit minima (`At a b n (i₀+k) (X k) 0`) and a
letter assignment `ks` with `MixedTieMenuActual.Letters X d i₀ ks` and the mixed cap
`6 ≤ ks k → vF n i₀ k ≤ 7`.

Proof, as in the note: a one-step backward lift (`lift`) by digits 1, 2, 3 using `At.cheap`,
`At.five`, `At.seven`, `At.cap`, `At.binary`, with the trit requirement `X_k ≡ 2 (mod 3)` after a
digit one; the separation of two visitors at one price is bounded by the paired cost
`F > g + 1` (`pair_cost`, extended here to a nonunit smaller visitor, `visit_defect`). The
finite backward chains are glued by a König argument (`pigeon`, finitely many unit minima at
each phase since `x < K x = U`).
-/

namespace CollatzConjecture.MixedTieBackwardChain

open Finset Function Erdos1135.Tao CollatzConjecture.HLPhaseBudget
  CollatzConjecture.MixedTieVisitorBridge CollatzConjecture.MixedTieVisitorTest
  CollatzConjecture.MixedTieMenuActual CollatzConjecture.MixedTiePairedCost

local notation "Lt" => MixedTieMenuCertificate.L

variable {a : ℕ} {b : ℤ} {n d : Seq}

/-- A mixed tie at phase `i` (n-54e86f81fc): two odd visitors at the minimum price `U_i`,
nonunits allowed, with different residues modulo three. -/
def Mixed (a : ℕ) (b : ℤ) (n : Seq) (i : ℕ) : Prop :=
  ∃ x z : ℕ, Odd x ∧ Odd z ∧ HLPhaseBudget.Visit a (b+i) x (K (n i)) ∧
    HLPhaseBudget.Visit a (b+i) z (K (n i)) ∧ x % 3 ≠ z % 3

theorem at_visit {i x : ℕ} (p : At a b n i x 0) : HLPhaseBudget.Visit a (b+i) x (K (n i)) :=
  ⟨p.1.phase, by simpa using p.2⟩

/-- The successor of any odd visitor is a unit point of the next phase. -/
theorem visit_next {c : ℤ} {z : ℕ} {v : ℝ} (o : Odd z) (p : HLPhaseBudget.Visit a c z v) :
    Point a (c+1) (syracuse z) := by
  have w := (shortcutOddOffset_iff_of_iterate (syracuseExponent z)).2 p.1
  obtain ⟨p1, q1⟩ := shortcut_syracuse_return o
  rw [p1, q1, Nat.cast_one] at w
  exact ⟨syracuse_odd _, syracuse_phase_unit _, w⟩

/-- `K z − z ≤ F_i` for every odd visitor at the minimum price, units or not. -/
theorem visit_defect (r : Row a b n d) {i z : ℕ} (o : Odd z)
    (p : HLPhaseBudget.Visit a (b+i) z (K (n i))) (hs : Summable (vw n i)) :
    K z - (z:ℝ) ≤ vF n i 0 := by
  have hU := vU_pos r i 0
  have hKz : K z = vU n i 0 := by rw [p.2]; simp [vU]
  have hKpos : 0 < K z := by rw [hKz]; exact hU
  have q1 : Point a (b+↑(i+1)) (syracuse z) := by
    have := visit_next o p
    rwa [Nat.cast_add, Nat.cast_one, ← add_assoc]
  have hg : Summable (fun j => vw n i (j+1) / 3) :=
    ((summable_nat_add_iff 1).mpr hs).div_const 3
  have hW0 : 0 ≤ vW n i 1 :=
    tsum_nonneg (fun j => by have := vw_pos r i (j+1); positivity)
  have hpart : ∀ m, ∑ j ∈ range m, 1 / (3 * K (syracuse^[j] z)) ≤
      1 / (3 * K z) + vW n i 1 := by
    intro m
    rcases m with _ | m
    · rw [sum_range_zero]
      have : 0 < 1 / (3 * K z) := by positivity
      linarith
    · rw [sum_range_succ', iterate_zero_apply]
      have hrest : ∑ j ∈ range m, 1 / (3 * K (syracuse^[j+1] z)) ≤ vW n i 1 := by
        calc ∑ j ∈ range m, 1 / (3 * K (syracuse^[j+1] z))
            ≤ ∑ j ∈ range m, vw n i (j+1) / 3 := by
              apply sum_le_sum
              intro j _
              have hl : K (n (i+1+j)) ≤ K (syracuse^[j+1] z) := by
                rw [iterate_succ_apply]
                exact r.least _ _ (q1.iter j)
              have hU' := vU_pos r i (j+1)
              have e : vU n i (j+1) = K (n (i+1+j)) := by
                unfold vU; rw [show i+(j+1) = i+1+j by omega]
              calc 1 / (3 * K (syracuse^[j+1] z)) ≤ 1 / (3 * vU n i (j+1)) :=
                    one_div_le_one_div_of_le (by positivity) (by rw [e]; linarith)
                _ = vw n i (j+1) / 3 := by unfold vw; ring
          _ ≤ ∑' j, vw n i (j+1) / 3 :=
              hg.sum_le_tsum _ (fun j _ => by have := vw_pos r i (j+1); positivity)
          _ = vW n i 1 := rfl
      linarith
  have hdef := defect_le_of_partial o (p.1.hasUnboundedOrbit r.escape) hpart
  have hWs := vW_succ hs 0
  have hFw := vF_mul_vw r i 0
  simp only [zero_add] at hWs
  have hW1 : vW n i 1 = vF n i 0 * vw n i 0 - vw n i 0 / 3 := by linarith
  have e1 : K z - (z:ℝ) = K z * (1 - (z:ℝ) / K z) := by field_simp
  rw [e1]
  have hne := hU.ne'
  calc K z * (1 - (z:ℝ) / K z) ≤ K z * (1 / (3 * K z) + vW n i 1) :=
        mul_le_mul_of_nonneg_left hdef hKpos.le
    _ = vF n i 0 := by
        rw [hW1, hKz]
        unfold vw
        field_simp
        ring

/-- **Paired cost for visitors.** Two odd visitors `x < x + g` at the minimum price, the smaller
possibly a nonunit, force `F_i > g + 1`. -/
theorem pair_cost (r : Row a b n d) {i x g : ℕ} (hs : Summable (vw n i))
    (ox : Odd x) (hx : HLPhaseBudget.Visit a (b+i) x (K (n i)))
    (oy : Odd (x+g)) (hy : HLPhaseBudget.Visit a (b+i) (x+g) (K (n i))) :
    (g:ℝ) + 1 < vF n i 0 := by
  have h1 := visit_defect r ox hx hs
  have h2 := add_one_lt oy (hy.1.hasUnboundedOrbit r.escape)
  have hK : K x = K (x+g) := by rw [hx.2, hy.2]
  push_cast at h2
  linarith

/-- Under `F_i ≤ 7` two odd visitors at the minimum price are at most `5` apart. -/
theorem close (r : Row a b n d) {i x z : ℕ} (hs : Summable (vw n i))
    (ox : Odd x) (hx : HLPhaseBudget.Visit a (b+i) x (K (n i)))
    (oz : Odd z) (hz : HLPhaseBudget.Visit a (b+i) z (K (n i))) (hcap : vF n i 0 ≤ 7) :
    x ≤ z + 5 ∧ z ≤ x + 5 := by
  constructor
  · by_contra h
    obtain ⟨g, rfl⟩ : ∃ g, x = z + g := ⟨x - z, by omega⟩
    have h1 := pair_cost r hs oz hz ox hx
    have h2 : (g:ℝ) < 6 := by linarith
    have h3 : g < 6 := by exact_mod_cast h2
    omega
  · by_contra h
    obtain ⟨g, rfl⟩ : ∃ g, z = x + g := ⟨z - x, by omega⟩
    have h1 := pair_cost r hs ox hx oz hz
    have h2 : (g:ℝ) < 6 := by linarith
    have h3 : g < 6 := by exact_mod_cast h2
    omega

/-- An actual gap at most two: `3x+1` is not divisible by eight. -/
theorem not_eight {x : ℕ} (o : Odd x) (h : syracuseExponent x ≤ 2) : ¬ 8 ∣ 3*x+1 := by
  have v := two_pow_syracuseExponent_mul_syracuse x
  have so := Nat.odd_iff.mp (syracuse_odd x)
  have pos := syracuseExponent_pos_of_odd o
  intro hd
  rcases (show syracuseExponent x = 1 ∨ syracuseExponent x = 2 by omega) with e | e <;>
    rw [e] at v <;> norm_num at v <;> omega

/-- At a digit one there is no pair of distinct visitors at the price: their successors would be
two unit minima at least six apart, so `F_{k+1} > 7`. -/
theorem digit_one (r : Row a b n d) {i₀ k : ℕ} (hs : Summable (vw n i₀))
    (hcap : vF n i₀ (k+1) ≤ 7) {x z y w : ℕ} (hy : At a b n (i₀+k+1) y 0)
    (hw : At a b n (i₀+k+1) w 0) (ex : 3*x+1 = 2*y) (ez : 3*z+1 = 2*w) (ne : x ≠ z) : False := by
  have yo := Nat.odd_iff.mp hy.1.odd
  have wo := Nat.odd_iff.mp hw.1.odd
  have hs1 := summable_shift hs (k+1)
  have e1 : vF n (i₀+(k+1)) 0 = vF n i₀ (k+1) := vF_eq (by omega)
  rw [show i₀+k+1 = i₀+(k+1) by omega] at hy hw
  rcases Nat.lt_or_ge y w with h | h
  · obtain ⟨g, rfl⟩ : ∃ g, w = y + g := ⟨w - y, by omega⟩
    have h1 := paired_cost r hs1 hy hw
    have h2 : (g:ℝ) < 6 := by linarith
    have h3 : g < 6 := by exact_mod_cast h2
    omega
  · obtain ⟨g, rfl⟩ : ∃ g, y = w + g := ⟨y - w, by omega⟩
    have h1 := paired_cost r hs1 hw hy
    have h2 : (g:ℝ) < 6 := by linarith
    have h3 : g < 6 := by exact_mod_cast h2
    omega

/-- The ordinary parent of a unit minimum at the next phase visits at today's price. -/
theorem parent_visit (r : Row a b n d) {i y z e : ℕ} (hy : At a b n (i+1) y 0) (oz : Odd z)
    (e₀ : 0 < e) (eq : 3*z+1 = 2^e*y) (he : e = d i) :
    HLPhaseBudget.Visit a (b+i) z (K (n i)) := by
  have s : HLPhaseBudget.Visit a ((b+i)+1) y (K (n (i+1))) := by
    refine ⟨?_, by simpa using hy.2⟩
    have := hy.1.phase
    rwa [Nat.cast_add, Nat.cast_one, ← add_assoc] at this
  refine (Visit.affine r.escape oz e₀ eq (w := K (n (i+1))) (v := K (n i)) ?_).mp s
  rw [r.step, he]
  field_simp

/-- The actual successor of a unit minimum after a digit one has residue `2`. -/
theorem trit_point (r : Row a b n d) {i₀ k : ℕ} (hk : 0 < k) (h1 : d (i₀+k-1) = 1) :
    ∃ w, At a b n (i₀+k) w 0 ∧ w % 3 = 2 := by
  obtain ⟨p, _, m⟩ := (r.arrival (i₀+k-1)).unit_step r h1
  rw [show i₀+k-1+1 = i₀+k by omega] at p
  exact ⟨_, p, m⟩

/-- At a digit two the next unit minimum has residue `1, 4, 5` or `7` modulo nine. -/
theorem res_two (r : Row a b n d) {i y : ℕ} (hy : At a b n (i+1) y 0) (h2 : d i = 2) :
    y % 9 = 1 ∨ y % 9 = 4 ∨ y % 9 = 5 ∨ y % 9 = 7 := by
  have v := hy.cheap r
  have u := hy.1.unit
  unfold leastOddUnitParentExponent at v
  have : y % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases w : y % 9 <;> simp at v <;> omega

/-- A unit minimum at date `k` obeying the trit requirement. -/
def Ok (a : ℕ) (b : ℤ) (n d : Seq) (i₀ k x : ℕ) : Prop :=
  At a b n (i₀+k) x 0 ∧ (0 < k → d (i₀+k-1) = 1 → x % 3 = 2)

/-- The pair `(X_k, X_{k+1}) = (x, y)` reads a letter of the 12-letter table, with the flag and
the mixed cap. -/
def Step (n d : Seq) (i₀ k x y : ℕ) : Prop :=
  ∃ l, l < 12 ∧ (Lt l).x = x % 3 ∧ (Lt l).y = y % 3 ∧ (Lt l).d = d (i₀+k) ∧
    (Lt l).q = 3 * (x : ℤ) + 1 - 2^(d (i₀+k)) * (y : ℤ) ∧
    (0 < k → (Lt l).t = true → d (i₀+k-1) = 1) ∧ (6 ≤ l → vF n i₀ k ≤ 7)

theorem L0 : Lt 0 = ⟨1,2,1,0,false⟩ := rfl
theorem L1 : Lt 1 = ⟨2,2,1,0,false⟩ := rfl
theorem L2 : Lt 2 = ⟨1,1,2,0,false⟩ := rfl
theorem L3 : Lt 3 = ⟨2,1,2,0,false⟩ := rfl
theorem L4 : Lt 4 = ⟨1,2,2,2,false⟩ := rfl
theorem L5 : Lt 5 = ⟨1,1,3,2,false⟩ := rfl
theorem L6 : Lt 6 = ⟨1,1,2,-6,false⟩ := rfl
theorem L7 : Lt 7 = ⟨2,1,2,6,false⟩ := rfl
theorem L8 : Lt 8 = ⟨2,1,2,-6,true⟩ := rfl
theorem L9 : Lt 9 = ⟨2,2,2,14,true⟩ := rfl
theorem L10 : Lt 10 = ⟨2,1,3,-4,true⟩ := rfl
theorem L11 : Lt 11 = ⟨2,1,3,14,true⟩ := rfl

theorem mk_step {i₀ k x y l X Y D : ℕ} {Q : ℤ} {T : Bool}
    (hL : Lt l = ⟨X, Y, D, Q, T⟩) (hl : l < 12) (hx : X = x % 3) (hy : Y = y % 3)
    (hd : D = d (i₀+k)) (hq : Q = 3 * (x:ℤ) + 1 - 2^D * (y:ℤ))
    (ht : 0 < k → T = true → d (i₀+k-1) = 1) (hc : 6 ≤ l → vF n i₀ k ≤ 7) :
    Step n d i₀ k x y := by
  subst hd
  exact ⟨l, hl, by rw [hL]; exact hx, by rw [hL]; exact hy, by rw [hL], by rw [hL]; exact hq,
    by rw [hL]; exact ht, hc⟩

theorem ok_exists (r : Row a b n d) (i₀ k : ℕ) : ∃ x, Ok a b n d i₀ k x := by
  by_cases T : 0 < k ∧ d (i₀+k-1) = 1
  · obtain ⟨w, p, m⟩ := trit_point r T.1 T.2
    exact ⟨w, p, fun _ _ => m⟩
  · exact ⟨n (i₀+k), r.arrival _, fun h1 h2 => (T ⟨h1, h2⟩).elim⟩

/-- **The backward lift** (n-54e86f81fc, digits 1, 2, 3). -/
theorem lift (r : Row a b n d) {i₀ : ℕ} (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀+k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k+1) ≤ 7)
    (k y : ℕ) (hy : Ok a b n d i₀ (k+1) y) :
    ∃ x, Ok a b n d i₀ k x ∧ Step n d i₀ k x y := by
  obtain ⟨hy1, hyr⟩ := hy
  rw [show i₀+(k+1) = i₀+k+1 by omega] at hy1
  have hyr' : d (i₀+k) = 1 → y % 3 = 2 := fun h =>
    hyr (by omega) (by rw [show i₀+(k+1)-1 = i₀+k by omega]; exact h)
  have hsk := summable_shift hs k
  have eF : vF n (i₀+k) 0 = vF n i₀ k := vF_eq (by omega)
  have yo := Nat.odd_iff.mp hy1.1.odd
  have yu := hy1.1.unit
  have hD1 := r.pos (i₀+k)
  have hcap := hy1.cap r
  rcases (show d (i₀+k) = 1 ∨ d (i₀+k) = 2 ∨ d (i₀+k) = 3 by omega) with hD | hD | hD
  · -- digit one: the ordinary parent, a unit since there is no mixed pair
    have y2 := hyr' hD
    obtain ⟨z, hz⟩ : ∃ z, z = (2*y-1)/3 := ⟨_, rfl⟩
    have ez : 3*z+1 = 2*y := by omega
    have oz : Odd z := Nat.odd_iff.mpr (by omega)
    have pz := parent_visit r hy1 oz (e := 1) (by norm_num) (by rw [pow_one]; exact ez) hD.symm
    have zu : ¬ 3 ∣ z := by
      intro h3
      have nA := r.arrival (i₀+k)
      have nu := nA.1.unit
      have hm : Mixed a b n (i₀+k) :=
        ⟨n (i₀+k), z, nA.1.odd, oz, at_visit nA, pz, by omega⟩
      obtain ⟨s1, s2, _⟩ := nA.unit_step r hD
      exact digit_one r hs (hmix k hm).2 hy1 s1 ez s2.symm (by intro h; rw [h] at h3; exact nu h3)
    have zA : At a b n (i₀+k) z 0 := ⟨⟨oz, zu, pz.1⟩, by rw [pz.2]; simp⟩
    have zr : 0 < k → d (i₀+k-1) = 1 → z % 3 = 2 := by
      intro hk h1
      obtain ⟨w, hw, w2⟩ := trit_point r hk h1
      by_contra hz2
      have hm : Mixed a b n (i₀+k) := ⟨w, z, hw.1.odd, oz, at_visit hw, pz, by omega⟩
      obtain ⟨s1, s2, _⟩ := hw.unit_step r hD
      exact digit_one r hs (hmix k hm).2 hy1 s1 ez s2.symm (by omega)
    refine ⟨z, ⟨zA, zr⟩, ?_⟩
    rcases (show z % 3 = 1 ∨ z % 3 = 2 by omega) with h | h
    · exact mk_step L0 (by norm_num) (by omega) (by omega) hD.symm (by norm_num <;> omega)
        (by simp) (fun h => absurd h (by norm_num))
    · exact mk_step L1 (by norm_num) (by omega) (by omega) hD.symm (by norm_num <;> omega)
        (by simp) (fun h => absurd h (by norm_num))
  · -- digit two
    rcases res_two r hy1 hD with h9 | h9 | h9 | h9
    · -- y ≡ 1 (mod 9): ordinary parent z ≡ 1
      obtain ⟨z, hz⟩ : ∃ z, z = (4*y-1)/3 := ⟨_, rfl⟩
      have ez : 3*z+1 = 4*y := by omega
      have oz : Odd z := Nat.odd_iff.mpr (by omega)
      have pz := parent_visit r hy1 oz (e := 2) (by norm_num) (by rw [ez]; norm_num) hD.symm
      have zA : At a b n (i₀+k) z 0 := ⟨⟨oz, by omega, pz.1⟩, by rw [pz.2]; simp⟩
      by_cases T : 0 < k ∧ d (i₀+k-1) = 1
      · obtain ⟨w, hw, w2⟩ := trit_point r T.1 T.2
        have hm : Mixed a b n (i₀+k) := ⟨w, z, hw.1.odd, oz, at_visit hw, pz, by omega⟩
        have cap := (hmix k hm).1
        have c0 : vF n (i₀+k) 0 ≤ 7 := by rw [eF]; exact cap
        obtain ⟨c1, c2⟩ := close r hsk oz pz hw.1.odd (at_visit hw) c0
        have hb := not_eight hw.1.odd (hw.binary r)
        have wo := Nat.odd_iff.mp hw.1.odd
        have hwz : w + 2 = z := by omega
        exact ⟨w, ⟨hw, fun _ _ => w2⟩, mk_step L8 (by norm_num) (by omega) (by omega) hD.symm
          (by norm_num <;> omega) (fun _ _ => T.2) (fun _ => cap)⟩
      · exact ⟨z, ⟨zA, fun h1 h2 => (T ⟨h1, h2⟩).elim⟩, mk_step L2 (by norm_num) (by omega)
          (by omega) hD.symm (by norm_num <;> omega) (by simp) (fun h => absurd h (by norm_num))⟩
    · -- y ≡ 4 (mod 9): ordinary parent z ≡ 2
      obtain ⟨z, hz⟩ : ∃ z, z = (4*y-1)/3 := ⟨_, rfl⟩
      have ez : 3*z+1 = 4*y := by omega
      have oz : Odd z := Nat.odd_iff.mpr (by omega)
      have pz := parent_visit r hy1 oz (e := 2) (by norm_num) (by rw [ez]; norm_num) hD.symm
      have zA : At a b n (i₀+k) z 0 := ⟨⟨oz, by omega, pz.1⟩, by rw [pz.2]; simp⟩
      exact ⟨z, ⟨zA, fun _ _ => by omega⟩, mk_step L3 (by norm_num) (by omega)
          (by omega) hD.symm (by norm_num <;> omega) (by simp) (fun h => absurd h (by norm_num))⟩
    · -- y ≡ 5 (mod 9): the double edge z = (4y+1)/3
      have h5 := (hy1.five r h9).2 hD
      obtain ⟨z, hz⟩ : ∃ z, z = (4*y+1)/3 := ⟨_, rfl⟩
      rw [← hz] at h5
      by_cases T : 0 < k ∧ d (i₀+k-1) = 1
      · obtain ⟨w, hw, w2⟩ := trit_point r T.1 T.2
        have zo := Nat.odd_iff.mp h5.1.odd
        have hm : Mixed a b n (i₀+k) :=
          ⟨w, z, hw.1.odd, h5.1.odd, at_visit hw, at_visit h5, by omega⟩
        have cap := (hmix k hm).1
        have c0 : vF n (i₀+k) 0 ≤ 7 := by rw [eF]; exact cap
        obtain ⟨c1, c2⟩ := close r hsk h5.1.odd (at_visit h5) hw.1.odd (at_visit hw) c0
        have hb := not_eight hw.1.odd (hw.binary r)
        have wo := Nat.odd_iff.mp hw.1.odd
        have hwz : w = z + 4 := by omega
        exact ⟨w, ⟨hw, fun _ _ => w2⟩, mk_step L9 (by norm_num) (by omega) (by omega) hD.symm
          (by norm_num <;> omega) (fun _ _ => T.2) (fun _ => cap)⟩
      · exact ⟨z, ⟨h5, fun h1 h2 => (T ⟨h1, h2⟩).elim⟩, mk_step L4 (by norm_num) (by omega)
          (by omega) hD.symm (by norm_num <;> omega) (by simp) (fun h => absurd h (by norm_num))⟩
    · -- y ≡ 7 (mod 9): the ordinary parent is a multiple of three
      obtain ⟨z, hz⟩ : ∃ z, z = (4*y-1)/3 := ⟨_, rfl⟩
      have ez : 3*z+1 = 4*y := by omega
      have oz : Odd z := Nat.odd_iff.mpr (by omega)
      have pz := parent_visit r hy1 oz (e := 2) (by norm_num) (by rw [ez]; norm_num) hD.symm
      obtain ⟨x, hx, hxr⟩ := ok_exists r i₀ k
      have xu := hx.1.unit
      have hm : Mixed a b n (i₀+k) := ⟨x, z, hx.1.odd, oz, at_visit hx, pz, by omega⟩
      have cap := (hmix k hm).1
      have c0 : vF n (i₀+k) 0 ≤ 7 := by rw [eF]; exact cap
      obtain ⟨c1, c2⟩ := close r hsk hx.1.odd (at_visit hx) oz pz c0
      have hb := not_eight hx.1.odd (hx.binary r)
      have xo := Nat.odd_iff.mp hx.1.odd
      rcases (show x = z + 2 ∨ x + 2 = z by omega) with e | e
      · exact ⟨x, ⟨hx, hxr⟩, mk_step L7 (by norm_num) (by omega) (by omega) hD.symm
          (by norm_num <;> omega) (by simp) (fun _ => cap)⟩
      · exact ⟨x, ⟨hx, hxr⟩, mk_step L6 (by norm_num) (by omega) (by omega) hD.symm
          (by norm_num <;> omega) (by simp) (fun _ => cap)⟩
  · -- digit three: y ≡ 7 (mod 9), z = (8y+1)/3
    have h9 := hcap.2 hD
    have h7 := (hy1.seven r h9).2 hD
    obtain ⟨z, hz⟩ : ∃ z, z = (8*y+1)/3 := ⟨_, rfl⟩
    rw [← hz] at h7
    by_cases T : 0 < k ∧ d (i₀+k-1) = 1
    · obtain ⟨w, hw, w2⟩ := trit_point r T.1 T.2
      have zo := Nat.odd_iff.mp h7.1.odd
      have hm : Mixed a b n (i₀+k) :=
        ⟨w, z, hw.1.odd, h7.1.odd, at_visit hw, at_visit h7, by omega⟩
      have cap := (hmix k hm).1
      have c0 : vF n (i₀+k) 0 ≤ 7 := by rw [eF]; exact cap
      obtain ⟨c1, c2⟩ := close r hsk h7.1.odd (at_visit h7) hw.1.odd (at_visit hw) c0
      have wo := Nat.odd_iff.mp hw.1.odd
      rcases (show w + 2 = z ∨ w = z + 4 by omega) with e | e
      · exact ⟨w, ⟨hw, fun _ _ => w2⟩, mk_step L10 (by norm_num) (by omega) (by omega) hD.symm
          (by norm_num <;> omega) (fun _ _ => T.2) (fun _ => cap)⟩
      · exact ⟨w, ⟨hw, fun _ _ => w2⟩, mk_step L11 (by norm_num) (by omega) (by omega) hD.symm
          (by norm_num <;> omega) (fun _ _ => T.2) (fun _ => cap)⟩
    · exact ⟨z, ⟨h7, fun h1 h2 => (T ⟨h1, h2⟩).elim⟩, mk_step L5 (by norm_num) (by omega)
        (by omega) hD.symm (by norm_num <;> omega) (by simp) (fun h => absurd h (by norm_num))⟩

/-! ## König: one infinite chain from the finite backward chains -/

/-- `Reach k x m`: a valid chain of length `m` starts at `x` at date `k`. -/
def Reach (a : ℕ) (b : ℤ) (n d : Seq) (i₀ : ℕ) : ℕ → ℕ → ℕ → Prop
  | k, x, 0 => Ok a b n d i₀ k x
  | k, x, m+1 => Ok a b n d i₀ k x ∧ ∃ y, Step n d i₀ k x y ∧ Reach a b n d i₀ (k+1) y m

variable {i₀ : ℕ}

theorem reach_zero {k x : ℕ} : Reach a b n d i₀ k x 0 ↔ Ok a b n d i₀ k x := Iff.rfl

theorem reach_succ {k x m : ℕ} : Reach a b n d i₀ k x (m+1) ↔
    Ok a b n d i₀ k x ∧ ∃ y, Step n d i₀ k x y ∧ Reach a b n d i₀ (k+1) y m := Iff.rfl

theorem reach_ok {k x m : ℕ} (h : Reach a b n d i₀ k x m) : Ok a b n d i₀ k x := by
  cases m with
  | zero => exact reach_zero.mp h
  | succ m => exact (reach_succ.mp h).1

theorem reach_mono : ∀ m k x, Reach a b n d i₀ k x (m+1) → Reach a b n d i₀ k x m
  | 0, _, _, h => reach_zero.mpr (reach_succ.mp h).1
  | m+1, k, _, h => by
    obtain ⟨h0, y, hs, hy⟩ := reach_succ.mp h
    exact reach_succ.mpr ⟨h0, y, hs, reach_mono m (k+1) y hy⟩

theorem reach_le {k x M m : ℕ} (hm : M ≤ m) (h : Reach a b n d i₀ k x m) :
    Reach a b n d i₀ k x M := by
  induction hm with
  | refl => exact h
  | step _ ih => exact ih (reach_mono _ _ _ h)

theorem reach_back (r : Row a b n d) (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀+k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k+1) ≤ 7) :
    ∀ m k y, Ok a b n d i₀ (k+m) y → ∃ x, Reach a b n d i₀ k x m
  | 0, _, y, h => ⟨y, reach_zero.mpr (by simpa using h)⟩
  | m+1, k, y, h => by
    obtain ⟨x', hx'⟩ := reach_back r hs hmix m (k+1) y
      (by rw [show k+1+m = k+(m+1) by omega]; exact h)
    obtain ⟨x, hx, hst⟩ := lift r hs hmix k x' (reach_ok hx')
    exact ⟨x, reach_succ.mpr ⟨hx, x', hst, hx'⟩⟩

/-- Finitely many unit minima at each phase: `x < K x = U`. -/
theorem ok_lt (r : Row a b n d) {k x : ℕ} (h : Ok a b n d i₀ k x) :
    x < ⌈K (n (i₀+k))⌉₊ := by
  have h1 := add_one_lt h.1.1.odd (h.1.1.phase.hasUnboundedOrbit r.escape)
  have h2 : K x = K (n (i₀+k)) := by simpa using h.1.2
  rw [h2] at h1
  exact Nat.lt_ceil.mpr (by linarith)

/-- Pigeonhole: a bounded sequence takes some value infinitely often. -/
theorem pigeon (B : ℕ) (f : ℕ → ℕ) (hf : ∀ m, f m < B) :
    ∃ v, ∀ M, ∃ m, M ≤ m ∧ f m = v := by
  by_contra h
  push_neg at h
  choose M hM using h
  have hle : M (f (∑ v ∈ range B, M v)) ≤ ∑ v ∈ range B, M v :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (hf _))
  exact hM _ _ hle rfl

theorem good_zero (r : Row a b n d) (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀+k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k+1) ≤ 7) :
    ∃ x, ∀ m, Reach a b n d i₀ 0 x m := by
  have h : ∀ m, ∃ x, Reach a b n d i₀ 0 x m := fun m => by
    obtain ⟨y, hy⟩ := ok_exists r i₀ (0+m)
    exact reach_back r hs hmix m 0 y hy
  choose f hf using h
  obtain ⟨v, hv⟩ := pigeon _ f (fun m => ok_lt r (reach_ok (hf m)))
  refine ⟨v, fun M => ?_⟩
  obtain ⟨m, hm, e⟩ := hv M
  rw [← e]
  exact reach_le hm (hf m)

theorem good_step (r : Row a b n d) {k x : ℕ} (h : ∀ m, Reach a b n d i₀ k x m) :
    ∃ y, Step n d i₀ k x y ∧ ∀ m, Reach a b n d i₀ (k+1) y m := by
  have h' : ∀ m, ∃ y, Step n d i₀ k x y ∧ Reach a b n d i₀ (k+1) y m :=
    fun m => (reach_succ.mp (h (m+1))).2
  choose f hf1 hf2 using h'
  obtain ⟨v, hv⟩ := pigeon _ f (fun m => ok_lt r (reach_ok (hf2 m)))
  obtain ⟨m0, -, e0⟩ := hv 0
  refine ⟨v, by rw [← e0]; exact hf1 m0, fun M => ?_⟩
  obtain ⟨m, hm, e⟩ := hv M
  rw [← e]
  exact reach_le hm (hf2 m)

theorem chain (r : Row a b n d) (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀+k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k+1) ≤ 7) :
    ∃ X : Seq, ∀ k, Ok a b n d i₀ k (X k) ∧ Step n d i₀ k (X k) (X (k+1)) := by
  obtain ⟨x0, h0⟩ := good_zero r hs hmix
  have hs' : ∀ k x, ∃ y, (∀ m, Reach a b n d i₀ k x m) →
      Step n d i₀ k x y ∧ ∀ m, Reach a b n d i₀ (k+1) y m := by
    intro k x
    by_cases h : ∀ m, Reach a b n d i₀ k x m
    · obtain ⟨y, hy⟩ := good_step r h
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose g hg using hs'
  let X : Seq := fun k => Nat.rec x0 (fun k x => g k x) k
  have hX : ∀ k, ∀ m, Reach a b n d i₀ k (X k) m := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact (hg k (X k) ih).2
  exact ⟨X, fun k => ⟨reach_ok (hX k 0), (hg k (X k) (hX k)).1⟩⟩

/-- **(E) The backward chain.** On a tail where every mixed tie has `F ≤ 7` at its date and the
next, some chain of unit minima reads the 12-letter table with the mixed cap. -/
theorem backward_chain (r : Row a b n d) (hs : Summable (vw n i₀))
    (hmix : ∀ k, Mixed a b n (i₀+k) → vF n i₀ k ≤ 7 ∧ vF n i₀ (k+1) ≤ 7) :
    ∃ X : Seq, ∃ ks : ℕ → ℕ, (∀ k, At a b n (i₀+k) (X k) 0) ∧ Letters X d i₀ ks ∧
      (∀ k, 6 ≤ ks k → vF n i₀ k ≤ 7) := by
  obtain ⟨X, hX⟩ := chain r hs hmix
  choose ks hks using fun k => (hX k).2
  exact ⟨X, ks, fun k => (hX k).1.1,
    ⟨fun k => (hks k).1, fun k => (hks k).2.1, fun k => (hks k).2.2.1,
      fun k => (hks k).2.2.2.1, fun k => (hks k).2.2.2.2.1, fun k => (hks k).2.2.2.2.2.1⟩,
    fun k => (hks k).2.2.2.2.2.2⟩

#print axioms backward_chain

end CollatzConjecture.MixedTieBackwardChain
