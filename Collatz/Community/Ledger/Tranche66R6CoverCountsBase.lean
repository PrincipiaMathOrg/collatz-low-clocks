import Mathlib
import Collatz.Community.Ledger.Tranche66R6CoverExact
namespace CollatzConjecture.Tranche66R6Cover
def tile2 : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | a + 1, w, m => let M := tile2 a w m; M ||| (M <<< (w * 2 ^ a))
def tile3 : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | b + 1, w, m => let M := tile3 b w m;
      M ||| (M <<< (w * 3 ^ b)) ||| (M <<< (2 * (w * 3 ^ b)))
theorem sub_mod_of_dvd {y W w : Nat} (hdvd : w ∣ W) (hW : W ≤ y) :
    (y - W) % w = y % w := by
  have h1 : (y - W + W) % w = y % w := by rw [Nat.sub_add_cancel hW]
  rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, Nat.add_zero,
    Nat.mod_mod] at h1
  exact h1
theorem testBit_tile2_ge : ∀ (a w m : Nat),
    (∀ z, w ≤ z → m.testBit z = false) →
    ∀ z, w * 2 ^ a ≤ z → (tile2 a w m).testBit z = false
  | 0, w, m, hm, z, hz => by simpa [tile2] using hm z (by simpa using hz)
  | a + 1, w, m, hm, z, hz => by
      have ih := testBit_tile2_ge a w m hm
      simp only [tile2, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hW : w * 2 ^ (a + 1) = 2 * (w * 2 ^ a) := by ring
      rw [hW] at hz
      have h1 : (tile2 a w m).testBit z = false := ih z (by omega)
      have h2 : (tile2 a w m).testBit (z - w * 2 ^ a) = false :=
        ih _ (by omega)
      simp [h1, h2, show w * 2 ^ a ≤ z by omega]
theorem testBit_tile2 : ∀ (a w m : Nat),
    (∀ z, w ≤ z → m.testBit z = false) →
    ∀ y, y < w * 2 ^ a → (tile2 a w m).testBit y = m.testBit (y % w)
  | 0, w, m, _, y, hy => by
      simp [tile2, Nat.mod_eq_of_lt (by simpa using hy)]
  | a + 1, w, m, hm, y, hy => by
      have ih := testBit_tile2 a w m hm
      have hW : w * 2 ^ (a + 1) = 2 * (w * 2 ^ a) := by ring
      rw [hW] at hy
      simp only [tile2, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hcase : y < w * 2 ^ a
      · simp [ih y hcase, show ¬ (w * 2 ^ a ≤ y) by omega]
      · have hge : (tile2 a w m).testBit y = false :=
          testBit_tile2_ge a w m hm y (by omega)
        have hmod : (y - w * 2 ^ a) % w = y % w :=
          sub_mod_of_dvd (Dvd.intro _ rfl) (by omega)
        simp [hge, ih (y - w * 2 ^ a) (by omega), hmod,
          show w * 2 ^ a ≤ y by omega]
theorem testBit_tile3_ge : ∀ (b w m : Nat),
    (∀ z, w ≤ z → m.testBit z = false) →
    ∀ z, w * 3 ^ b ≤ z → (tile3 b w m).testBit z = false
  | 0, w, m, hm, z, hz => by simpa [tile3] using hm z (by simpa using hz)
  | b + 1, w, m, hm, z, hz => by
      have ih := testBit_tile3_ge b w m hm
      have hW : w * 3 ^ (b + 1) = 3 * (w * 3 ^ b) := by ring
      rw [hW] at hz
      simp only [tile3, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : (tile3 b w m).testBit z = false := ih z (by omega)
      have h2 : (tile3 b w m).testBit (z - w * 3 ^ b) = false := ih _ (by omega)
      have h3 : (tile3 b w m).testBit (z - 2 * (w * 3 ^ b)) = false :=
        ih _ (by omega)
      simp [h1, h2, h3, show w * 3 ^ b ≤ z by omega,
        show 2 * (w * 3 ^ b) ≤ z by omega]
theorem testBit_tile3 : ∀ (b w m : Nat),
    (∀ z, w ≤ z → m.testBit z = false) →
    ∀ y, y < w * 3 ^ b → (tile3 b w m).testBit y = m.testBit (y % w)
  | 0, w, m, _, y, hy => by
      simp [tile3, Nat.mod_eq_of_lt (by simpa using hy)]
  | b + 1, w, m, hm, y, hy => by
      have ih := testBit_tile3 b w m hm
      have hW : w * 3 ^ (b + 1) = 3 * (w * 3 ^ b) := by ring
      rw [hW] at hy
      simp only [tile3, Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h1 : y < w * 3 ^ b
      · simp [ih y h1, show ¬ (w * 3 ^ b ≤ y) by omega,
          show ¬ (2 * (w * 3 ^ b) ≤ y) by omega]
      · by_cases h2 : y < 2 * (w * 3 ^ b)
        · have hge : (tile3 b w m).testBit y = false :=
            testBit_tile3_ge b w m hm y (by omega)
          have hmod : (y - w * 3 ^ b) % w = y % w :=
            sub_mod_of_dvd (Dvd.intro _ rfl) (by omega)
          simp [hge, ih (y - w * 3 ^ b) (by omega), hmod,
            show w * 3 ^ b ≤ y by omega,
            show ¬ (2 * (w * 3 ^ b) ≤ y) by omega]
        · have hge : (tile3 b w m).testBit y = false :=
            testBit_tile3_ge b w m hm y (by omega)
          have hge2 : (tile3 b w m).testBit (y - w * 3 ^ b) = false :=
            testBit_tile3_ge b w m hm _ (by omega)
          have hmod : (y - 2 * (w * 3 ^ b)) % w = y % w :=
            sub_mod_of_dvd (by
              have : 2 * (w * 3 ^ b) = w * (2 * 3 ^ b) := by ring
              rw [this]; exact Dvd.intro _ rfl) (by omega)
          simp [hge, hge2, ih (y - 2 * (w * 3 ^ b)) (by omega), hmod,
            show w * 3 ^ b ≤ y by omega,
            show 2 * (w * 3 ^ b) ≤ y by omega]
theorem tile2_lt : ∀ (a w m : Nat), m < 2 ^ w → tile2 a w m < 2 ^ (w * 2 ^ a)
  | 0, w, m, hm => by simpa [tile2] using hm
  | a + 1, w, m, hm => by
      have ih := tile2_lt a w m hm
      have hW : w * 2 ^ (a + 1) = 2 * (w * 2 ^ a) := by ring
      rw [hW]
      simp only [tile2]
      apply Nat.or_lt_two_pow
      · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega))
      · rw [Nat.shiftLeft_eq]
        have hpos : (0 : Nat) < 2 ^ (w * 2 ^ a) := by positivity
        calc tile2 a w m * 2 ^ (w * 2 ^ a)
            < 2 ^ (w * 2 ^ a) * 2 ^ (w * 2 ^ a) :=
              Nat.mul_lt_mul_of_lt_of_le ih (le_refl _) hpos
          _ = 2 ^ (2 * (w * 2 ^ a)) := by rw [← pow_add]; ring_nf
theorem tile3_lt : ∀ (b w m : Nat), m < 2 ^ w → tile3 b w m < 2 ^ (w * 3 ^ b)
  | 0, w, m, hm => by simpa [tile3] using hm
  | b + 1, w, m, hm => by
      have ih := tile3_lt b w m hm
      have hW : w * 3 ^ (b + 1) = 3 * (w * 3 ^ b) := by ring
      rw [hW]
      simp only [tile3]
      have hpos : (0 : Nat) < 2 ^ (w * 3 ^ b) := by positivity
      have hshift1 : tile3 b w m <<< (w * 3 ^ b) < 2 ^ (3 * (w * 3 ^ b)) := by
        rw [Nat.shiftLeft_eq]
        calc tile3 b w m * 2 ^ (w * 3 ^ b)
            < 2 ^ (w * 3 ^ b) * 2 ^ (w * 3 ^ b) :=
              Nat.mul_lt_mul_of_lt_of_le ih (le_refl _) hpos
          _ = 2 ^ (2 * (w * 3 ^ b)) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (3 * (w * 3 ^ b)) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      have hshift2 : tile3 b w m <<< (2 * (w * 3 ^ b)) < 2 ^ (3 * (w * 3 ^ b)) := by
        rw [Nat.shiftLeft_eq]
        calc tile3 b w m * 2 ^ (2 * (w * 3 ^ b))
            < 2 ^ (w * 3 ^ b) * 2 ^ (2 * (w * 3 ^ b)) :=
              Nat.mul_lt_mul_of_lt_of_le ih (le_refl _) (by positivity)
          _ = 2 ^ (3 * (w * 3 ^ b)) := by rw [← pow_add]; ring_nf
      exact Nat.or_lt_two_pow
        (Nat.or_lt_two_pow
          (lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (by omega)))
          hshift1) hshift2
def resMask (res : List Nat) : Nat :=
  res.foldl (fun acc r => acc ||| 2 ^ r) 0
theorem testBit_resMask (res : List Nat) (y : Nat) :
    (resMask res).testBit y = decide (y ∈ res) := by
  have key : ∀ (l : List Nat) (acc : Nat),
      (l.foldl (fun a r => a ||| 2 ^ r) acc).testBit y =
        (acc.testBit y || decide (y ∈ l)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r l ih =>
        intro acc
        simp only [List.foldl_cons, ih, Nat.testBit_or, List.mem_cons]
        by_cases h : y = r
        · subst h; simp [Nat.testBit_two_pow_self]
        · have hne : r ≠ y := fun hh => h hh.symm
          simp [h, Nat.testBit_two_pow_of_ne hne, Bool.or_assoc]
  simpa [resMask] using key res 0
theorem resMask_lt {res : List Nat} {p : Nat}
    (h : ∀ r ∈ res, r < p) : resMask res < 2 ^ p := by
  have key : ∀ (l : List Nat) (acc : Nat), acc < 2 ^ p →
      (∀ r ∈ l, r < p) → l.foldl (fun a r => a ||| 2 ^ r) acc < 2 ^ p := by
    intro l
    induction l with
    | nil => intro acc hacc _; simpa using hacc
    | cons r l ih =>
        intro acc hacc hl
        simp only [List.foldl_cons]
        refine ih _ ?_ (fun s hs => hl s (List.mem_cons_of_mem r hs))
        exact Nat.or_lt_two_pow hacc
          (Nat.pow_lt_pow_right (by norm_num) (hl r (by simp)))
  exact key res 0 (by positivity) h
def templateMask (t : Template) : Nat :=
  tile2 (13 - t.A) (2 ^ t.A * 3 ^ 6) (tile3 (6 - t.B) t.p (resMask t.res))
theorem testBit_templateMask {t : Template} (ht : t ∈ templates)
    {y : Nat} (hy : y < L) :
    (templateMask t).testBit y = decide (y % t.p ∈ t.res) := by
  obtain ⟨hA, hB, hres⟩ := template_bounds ht
  have hp : t.p = 2 ^ t.A * 3 ^ t.B := rfl
  have hge : ∀ z, t.p ≤ z → (resMask t.res).testBit z = false := by
    intro z hz
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (resMask_lt hres)
      (Nat.pow_le_pow_right (by norm_num) hz))
  have hwidth1 : 2 ^ t.A * 3 ^ 6 = t.p * 3 ^ (6 - t.B) := by
    rw [hp]
    have h36 : (3 : Nat) ^ 6 = 3 ^ t.B * 3 ^ (6 - t.B) := by
      rw [← pow_add]; congr 1; omega
    rw [h36]; ring
  have hge1 : ∀ z, 2 ^ t.A * 3 ^ 6 ≤ z →
      (tile3 (6 - t.B) t.p (resMask t.res)).testBit z = false := by
    intro z hz
    apply testBit_tile3_ge _ _ _ hge
    rw [← hwidth1]; exact hz
  have hL : L = (2 ^ t.A * 3 ^ 6) * 2 ^ (13 - t.A) := by
    have h8192 : L = 2 ^ 13 * 3 ^ 6 := by unfold L; norm_num
    have h213 : (2 : Nat) ^ 13 = 2 ^ t.A * 2 ^ (13 - t.A) := by
      rw [← pow_add]; congr 1; omega
    rw [h8192, h213]; ring
  unfold templateMask
  rw [testBit_tile2 _ _ _ hge1 y (by rw [← hL]; exact hy)]
  rw [testBit_tile3 _ _ _ hge (y % (2 ^ t.A * 3 ^ 6))
    (by rw [← hwidth1]
        exact Nat.mod_lt _ (show 0 < 2 ^ t.A * 3 ^ 6 by positivity))]
  have hmod : y % (2 ^ t.A * 3 ^ 6) % t.p = y % t.p := by
    apply Nat.mod_mod_of_dvd
    rw [hwidth1]; exact Dvd.intro _ rfl
  rw [hmod, testBit_resMask]
def unionMask : Nat :=
  templates.foldl (fun acc t => acc ||| templateMask t) 0
theorem testBit_unionMask {y : Nat} (hy : y < L) :
    unionMask.testBit y =
      decide (∃ t ∈ templates, y % t.p ∈ t.res) := by
  have key : ∀ (l : List Template) (acc : Nat),
      (∀ t ∈ l, t ∈ templates) →
      (l.foldl (fun a t => a ||| templateMask t) acc).testBit y =
        (acc.testBit y || decide (∃ t ∈ l, y % t.p ∈ t.res)) := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons t l ih =>
        intro acc hl
        have ht : t ∈ templates := hl t (by simp)
        simp only [List.foldl_cons, ih _ (fun s hs =>
          hl s (List.mem_cons_of_mem t hs)), Nat.testBit_or,
          testBit_templateMask ht hy]
        by_cases h : y % t.p ∈ t.res <;> simp [h, Bool.or_assoc, Bool.or_left_comm]
  simpa [unionMask] using key templates 0 (fun t ht => ht)
def universeMask : Nat := tile2 13 729 (tile3 5 3 6)
theorem testBit_universeMask {y : Nat} (hy : y < L) :
    universeMask.testBit y = decide (y % 3 ≠ 0) := by
  have hge : ∀ z, 3 ≤ z → Nat.testBit 6 z = false := by
    intro z hz
    exact Nat.testBit_eq_false_of_lt (by
      calc (6 : Nat) < 2 ^ 3 := by norm_num
        _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz)
  have hge1 : ∀ z, 729 ≤ z → (tile3 5 3 6).testBit z = false := by
    intro z hz
    apply testBit_tile3_ge _ _ _ hge
    show 3 * 3 ^ 5 ≤ z; norm_num at hz ⊢; omega
  unfold universeMask
  rw [testBit_tile2 _ _ _ hge1 y (by unfold L at hy; norm_num at hy ⊢; omega)]
  rw [testBit_tile3 _ _ _ hge (y % 729) (Nat.mod_lt _ (by norm_num))]
  have hmod : y % 729 % 3 = y % 3 := Nat.mod_mod_of_dvd y (by norm_num)
  rw [hmod]
  have : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : y % 3 <;> decide
theorem universeMask_lt : universeMask < 2 ^ L := by
  unfold universeMask L
  have h1 : tile3 5 3 6 < 2 ^ (3 * 3 ^ 5) := tile3_lt 5 3 6 (by norm_num)
  have h2 := tile2_lt 13 729 (tile3 5 3 6) (by norm_num at h1 ⊢; exact h1)
  norm_num at h2 ⊢; exact h2
def missingMask : Nat := universeMask ^^^ (universeMask &&& unionMask)
theorem missingMask_lt : missingMask < 2 ^ L :=
  Nat.xor_lt_two_pow universeMask_lt
    (lt_of_le_of_lt Nat.and_le_left universeMask_lt)
theorem testBit_missingMask {y : Nat} (hy : y < L) :
    missingMask.testBit y =
      decide (y % 3 ≠ 0 ∧ ∀ t ∈ templates, y % t.p ∉ t.res) := by
  unfold missingMask
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_universeMask hy,
    testBit_unionMask hy]
  by_cases h1 : y % 3 ≠ 0 <;> by_cases h2 : ∃ t ∈ templates, y % t.p ∈ t.res
  · simp [h1, h2]
  · have hf : ∀ t ∈ templates, y % t.p ∉ t.res :=
      fun t ht hmem => h2 ⟨t, ht, hmem⟩
    have hdec : decide (y % 3 ≠ 0 ∧
        ∀ t ∈ templates, y % t.p ∉ t.res) = true :=
      decide_eq_true_eq.mpr ⟨h1, hf⟩
    rw [hdec]
    simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
def classMask (c : Nat) : Nat :=
  tile3 4 (36 * 2048) (tile2 11 36 (2 ^ c))
theorem testBit_classMask {c y : Nat} (hc : c < 36) (hy : y < L) :
    (classMask c).testBit y = decide (y % 36 = c) := by
  have hge : ∀ z, 36 ≤ z → (2 ^ c).testBit z = false := by
    intro z hz
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le
      (Nat.pow_lt_pow_right (by norm_num) hc)
      (Nat.pow_le_pow_right (by norm_num) hz))
  have hge1 : ∀ z, 36 * 2048 ≤ z → (tile2 11 36 (2 ^ c)).testBit z = false := by
    intro z hz
    apply testBit_tile2_ge _ _ _ hge
    norm_num at hz ⊢; omega
  unfold classMask
  rw [testBit_tile3 _ _ _ hge1 y (by unfold L at hy; norm_num at hy ⊢; omega)]
  rw [testBit_tile2 _ _ _ hge (y % (36 * 2048)) (Nat.mod_lt _ (by norm_num))]
  have hmod : y % (36 * 2048) % 36 = y % 36 :=
    Nat.mod_mod_of_dvd y (by norm_num)
  rw [hmod]
  by_cases h : y % 36 = c
  · simp [h, Nat.testBit_two_pow_self]
  · have hne : c ≠ y % 36 := fun hh => h hh.symm
    simp [h, Nat.testBit_two_pow_of_ne hne]
/-! Population count by splitting the width in half down to 16 bits. -/
def popN : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => m % 2 + popN k (m / 2)
theorem popN_eq_countP : ∀ (k m : Nat),
    popN k m = (List.range k).countP (fun y => m.testBit y)
  | 0, _ => rfl
  | k + 1, m => by
      have hrange : List.range (k + 1) =
          [0] ++ (List.range k).map (fun x => 1 + x) := by
        have h := @List.range_add 1 k
        simpa [Nat.add_comm] using h
      rw [popN, popN_eq_countP k (m / 2), hrange, List.countP_append,
        List.countP_map]
      simp only [List.countP_cons, List.countP_nil, Function.comp_apply,
        Nat.add_zero]
      have hbit : ∀ y : Nat, (m / 2).testBit y = m.testBit (1 + y) := by
        intro y
        have h1 : m / 2 = m >>> 1 := by
          rw [Nat.shiftRight_eq_div_pow]
        rw [h1, Nat.testBit_shiftRight]
      rw [List.countP_congr (fun y _ => by rw [hbit y])]
      by_cases h : m % 2 = 0
      · have h0 : m.testBit 0 = false := by
          rw [Nat.testBit_zero]
          simp [h]
        simp [h, h0, Function.comp_def]
      · have h1 : m % 2 = 1 := by omega
        have h0 : m.testBit 0 = true := by
          rw [Nat.testBit_zero]
          simp [h1]
        simp [h1, h0, Function.comp_def]
theorem pop16_eq_countP : ∀ m : Nat, m < 65536 →
    popN 16 m = (List.range 16).countP (fun y => m.testBit y) :=
  fun m _ => popN_eq_countP 16 m
def countBits : Nat → Nat → Nat
  | w, m => if w ≤ 16 then popN 16 m
      else countBits (w / 2) (m % 2 ^ (w / 2)) +
        countBits (w - w / 2) (m / 2 ^ (w / 2))
termination_by w _ => w
decreasing_by
  · omega
  · omega
theorem countBits_eq_countP : ∀ (w m : Nat), m < 2 ^ w →
    countBits w m = (List.range w).countP (fun y => m.testBit y) := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
      intro m hm
      by_cases hw : w ≤ 16
      · rw [countBits]
        simp only [hw, if_true]
        have hm16 : m < 65536 :=
          lt_of_lt_of_le hm (by
            calc (2 : Nat) ^ w ≤ 2 ^ 16 :=
                  Nat.pow_le_pow_right (by norm_num) hw
              _ = 65536 := by norm_num)
        rw [pop16_eq_countP m hm16]
        have hsplit : List.range 16 =
            List.range w ++ (List.range (16 - w)).map (fun x => w + x) := by
          have h := @List.range_add w (16 - w)
          rwa [Nat.add_sub_cancel' hw] at h
        rw [hsplit, List.countP_append, List.countP_map]
        rw [Nat.add_eq_left, List.countP_eq_zero]
        intro y _
        simp only [Function.comp_apply]
        have hlt : m < 2 ^ (w + y) :=
          lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp [Nat.testBit_eq_false_of_lt hlt]
      · have hw2 : w / 2 < w := by omega
        have hw3 : w - w / 2 < w := by omega
        rw [countBits]
        simp only [hw, if_false]
        rw [ih (w / 2) hw2 _ (Nat.mod_lt _ (by positivity)),
          ih (w - w / 2) hw3 _ (by
            rw [Nat.div_lt_iff_lt_mul (by positivity : (0:Nat) < 2 ^ (w / 2))]
            calc m < 2 ^ w := hm
              _ = 2 ^ (w - w / 2) * 2 ^ (w / 2) := by
                  rw [← pow_add]; congr 1; omega)]
        have hsplit : List.range w = List.range (w / 2) ++
            (List.range (w - w / 2)).map (fun x => w / 2 + x) := by
          have h := @List.range_add (w / 2) (w - w / 2)
          rwa [Nat.add_sub_cancel' (by omega : w / 2 ≤ w)] at h
        rw [hsplit, List.countP_append, List.countP_map]
        congr 1
        · apply List.countP_congr
          intro y hy
          rw [List.mem_range] at hy
          rw [Nat.testBit_mod_two_pow]
          simp [hy]
        · apply List.countP_congr
          intro y _
          simp only [Function.comp_apply]
          rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
end CollatzConjecture.Tranche66R6Cover
