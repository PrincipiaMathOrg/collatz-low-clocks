import Collatz.Community.Ledger.DeepSlicePredCover

/-! Refined-price dyadic witness at depth E = 8 (deep slices A >= 6).

A predecessor word is *refined-affordable* when its slope is at most 27K/4
(K = 196609), the price of the refined predecessor-cover format. The 3-adic
point beta = 2262323/2^15 (about 69.04) admits no refined-affordable word ending
in I^8 on 67 mod 243. Hence no finite menu of such words covers every large
3-adic unit z with an endpoint m = 67 mod 243, m = -1 mod 2^E, for any E >= 8.
Internally numerators denote rationals with denominator 32768. -/

namespace CollatzConjecture.DeepSliceRefinedWitness

open DeepSliceOrbitChecker DeepSlicePredWitness DeepSlicePredCover

def refinedAffordable (w : List Letter) : Prop :=
  4 * (2 : ℤ) ^ w.length ≤ 27 * 196609 * denominator w

def apply32 (x : ℤ) : Letter → Option ℤ
  | .double => some (2 * x)
  | .inverse => if (2 * x - 32768) % 3 = 0 then some ((2 * x - 32768) / 3) else none

def run32 (x : ℤ) : List Letter → Option ℤ
  | [] => some x
  | l :: w => (apply32 x l).bind fun y => run32 y w

theorem run32_scale (x : ℤ) (w : List Letter) :
    run32 (32 * x) w = (run x w).map (fun y => 32 * y) := by
  induction w generalizing x with
  | nil => simp [run32, run]
  | cons l w ih =>
    cases l with
    | double =>
      have h2 : 2 * (32 * x) = 32 * (2 * x) := by ring
      simp only [run32, run, apply32, applyLetter, Option.bind_some, h2]
      exact ih _
    | inverse =>
      by_cases h : (2 * x - 1024) % 3 = 0
      · have h' : (2 * (32 * x) - 32768) % 3 = 0 := by omega
        have hq : (2 * (32 * x) - 32768) / 3 = 32 * ((2 * x - 1024) / 3) := by omega
        simp only [run32, run, apply32, applyLetter, h, h', ite_true, Option.bind_some, hq]
        exact ih _
      · have h' : ¬ (2 * (32 * x) - 32768) % 3 = 0 := by omega
        simp [run32, run, apply32, applyLetter, h, h']

theorem run32_append (x : ℤ) (u w : List Letter) :
    run32 x (u ++ w) = (run32 x u).bind fun y => run32 y w := by
  induction u generalizing x with
  | nil => rfl
  | cons l u ih =>
    simp only [List.cons_append, run32]
    cases apply32 x l <;> simp [ih]

theorem run32_split {x y : ℤ} {u w : List Letter}
    (h : run32 x (u ++ w) = some y) :
    ∃ z, run32 x u = some z ∧ run32 z w = some y := by
  rw [run32_append] at h
  cases hu : run32 x u with
  | none => simp [hu] at h
  | some z => exact ⟨z, rfl, by simpa [hu] using h⟩

theorem inverse32_exact {x y : ℤ} (h : apply32 x .inverse = some y) :
    3 * y = 2 * x - 32768 := by
  change (if (2 * x - 32768) % 3 = 0 then some ((2 * x - 32768) / 3) else none) = some y at h
  by_cases he : (2 * x - 32768) % 3 = 0
  · rw [ite_eq_left he] at h
    have hq := Option.some.inj h
    omega
  · simp [he] at h

theorem numerator_bound32 {x y : ℤ} {w : List Letter} (hr : run32 x w = some y) :
    denominator w * y ≤ 2 ^ w.length * x := by
  induction w generalizing x with
  | nil =>
    have he : x = y := Option.some.inj hr
    simp [denominator, he]
  | cons l w ih =>
    cases l with
    | double =>
      have hp : run32 (2 * x) w = some y := by simpa [run32, apply32] using hr
      calc
        _ = denominator w * y := rfl
        _ ≤ 2 ^ w.length * (2 * x) := ih hp
        _ = _ := by rw [List.length_cons, pow_succ]; ring
    | inverse =>
      cases hstep : apply32 x .inverse with
      | none => simp [run32, hstep] at hr
      | some z =>
        have hn : run32 z w = some y := by simpa [run32, hstep] using hr
        have he := inverse32_exact hstep
        calc
          _ = 3 * (denominator w * y) := by simp [denominator, mul_assoc]
          _ ≤ 3 * (2 ^ w.length * z) := mul_le_mul_of_nonneg_left (ih hn) (by decide)
          _ = 2 ^ w.length * (2 * x - 32768) := by rw [← he]; ring
          _ ≤ 2 ^ w.length * (2 * x) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          _ = _ := by rw [List.length_cons, pow_succ]; ring

theorem price_at_witness32 {w : List Letter} {y : ℤ}
    (hw : refinedAffordable w) (hr : run32 2262323 w = some y) :
    4 * y ≤ 27 * 196609 * 2262323 := by
  have h : denominator w * (4 * y) ≤ denominator w * (27 * 196609 * 2262323) := calc
    _ = 4 * (denominator w * y) := by ring
    _ ≤ 4 * (2 ^ w.length * 2262323) :=
      mul_le_mul_of_nonneg_left (numerator_bound32 hr) (by decide)
    _ = (4 * 2 ^ w.length) * 2262323 := by ring
    _ ≤ (27 * 196609 * denominator w) * 2262323 :=
      mul_le_mul_of_nonneg_right hw (by decide)
    _ = _ := by ring
  exact le_of_mul_le_mul_left h (denominator_pos w)

theorem translate_letter32 {x y : ℤ} {l : Letter} (hr : apply32 x l = some y)
    (j : ℕ) (a : ℤ) :
    ∃ b : ℤ, apply32 (x + 3 ^ (j + 1) * a) l = some (y + 3 ^ j * b) := by
  cases l with
  | double =>
    have hy : 2 * x = y := Option.some.inj hr
    refine ⟨6 * a, ?_⟩
    simp only [apply32, Option.some.injEq, pow_succ]
    rw [← hy]
    ring
  | inverse =>
    have he := inverse32_exact hr
    let s : ℤ := 3 ^ j * a
    have hx : x + 3 ^ (j + 1) * a = x + 3 * s := by
      simp only [s, pow_succ]
      ring
    refine ⟨2 * a, ?_⟩
    rw [hx]
    have hd : (2 * (x + 3 * s) - 32768) % 3 = 0 := by omega
    have hq : (2 * (x + 3 * s) - 32768) / 3 = y + 2 * s := by omega
    simp only [apply32, ite_eq_left hd, hq, Option.some.injEq, s]
    ring

theorem translate_word32 {x y : ℤ} {w : List Letter} (hr : run32 x w = some y)
    (k : ℕ) (a : ℤ) :
    ∃ b : ℤ, run32 (x + 3 ^ (w.length + k) * a) w = some (y + 3 ^ k * b) := by
  induction w generalizing x a with
  | nil =>
    have hy : x = y := Option.some.inj hr
    exact ⟨a, by simp [run32, hy]⟩
  | cons l w ih =>
    cases hf : apply32 x l with
    | none => simp [run32, hf] at hr
    | some z =>
      have hz : run32 z w = some y := by simpa [run32, hf] using hr
      obtain ⟨b, hb⟩ := translate_letter32 hf (w.length + k) a
      obtain ⟨c, hc⟩ := ih hz b
      have hl : (l :: w).length + k = (w.length + k) + 1 := by
        simp only [List.length_cons]
        omega
      refine ⟨c, ?_⟩
      rw [hl, run32, hb]
      exact hc

theorem tower_relation32 {x y : ℤ} (e : ℕ)
    (h : run32 x (List.replicate e Letter.inverse) = some y) :
    2 ^ e * (x + 32768) = 3 ^ e * (y + 32768) := by
  induction e generalizing x with
  | zero => simpa [run32] using (Option.some.inj h)
  | succ e ih =>
    rw [List.replicate_succ, run32] at h
    cases hfirst : apply32 x .inverse with
    | none => simp [hfirst] at h
    | some z =>
      have he := inverse32_exact hfirst
      have hr := ih (x := z) (by simpa [hfirst] using h)
      have hn : 2 * (x + 32768) = 3 * (z + 32768) := by omega
      calc
        _ = 2 ^ e * (2 * (x + 32768)) := by rw [pow_succ]; ring
        _ = 3 * (2 ^ e * (z + 32768)) := by rw [hn]; ring
        _ = _ := by rw [hr, pow_succ]; ring

def target32 (y : ℤ) : Prop := (y - 67 * 32768) % 243 = 0

def towerRemainder32 (x : ℤ) (e : ℕ) : ℤ :=
  (2 ^ e * (x + 32768) - 68 * 32768 * 3 ^ e) % 3 ^ (e + 5)

theorem tower_hits_of_target32 {x y : ℤ} {e : ℕ}
    (h : run32 x (List.replicate e Letter.inverse) = some y) (ht : target32 y) :
    towerRemainder32 x e = 0 := by
  have he := tower_relation32 e h
  have hd : (243 : ℤ) ∣ (y - 67 * 32768) := Int.dvd_iff_emod_eq_zero.mpr ht
  obtain ⟨k, hk⟩ := hd
  apply Int.emod_eq_zero_of_dvd
  refine ⟨k, ?_⟩
  calc
    _ = 3 ^ e * (y - 67 * 32768) := by rw [he]; ring
    _ = (3 : ℤ) ^ (e + 5) * k := by rw [hk, pow_add]; norm_num; ring

def children32 (x : ℤ) : List ℤ :=
  ([Letter.double, Letter.inverse]).filterMap (apply32 x)

def frontFrom32 : ℕ → ℤ → List ℤ
  | 0, x => [x]
  | n + 1, x => (children32 x).flatMap (frontFrom32 n)

theorem run32_mem_front {x y : ℤ} {w : List Letter} (h : run32 x w = some y) :
    y ∈ frontFrom32 w.length x := by
  induction w generalizing x with
  | nil => simpa [run32, frontFrom32] using h.symm
  | cons l w ih =>
    cases hfirst : apply32 x l with
    | none => simp [run32, hfirst] at h
    | some z =>
      simp only [List.length_cons, frontFrom32, List.mem_flatMap]
      refine ⟨z, ?_, ih (by simpa [run32, hfirst] using h)⟩
      exact List.mem_filterMap.mpr ⟨l, by cases l <;> simp, hfirst⟩

def targets8 : List ℕ :=
  [
   9298, 9299, 9300, 9303, 9304, 9306, 27891, 27895,
   27896, 27899, 27901, 27911, 27912, 27913, 27915, 27917,
   27919, 27920, 83689, 83697, 83699, 83705, 83709, 83710,
   83721, 83737, 83741, 83742, 83753, 83761, 83763, 83770,
   83787, 83788, 250971, 251099, 251131, 251139, 251141, 251227,
   251291, 251307, 251311, 251312, 251363, 251365, 251367, 251368,
   751377, 753425, 753937, 754065, 754097, 754105, 754107, 2262323]

def bad8 (n : ℕ) : Bool :=
  if n < 9298 || 2262323 < n then false else targets8.contains n

theorem bad8_of_mem : ∀ n ∈ targets8, bad8 n = true := by decide +kernel

theorem no_small_tower32 : ∀ e < 8, towerRemainder32 2262323 e ≠ 0 := by decide +kernel

theorem no_partial_tower32 :
    ∀ k < 15, ∀ x ∈ frontFrom32 k 2262323, towerRemainder32 x 8 ≠ 0 := by
  decide +kernel

theorem fifteen_is_integral :
    ∀ x ∈ frontFrom32 15 2262323, ∃ n ∈ targets8, 0 < n ∧ x = 32768 * (n : ℤ) := by
  decide +kernel

theorem integral_letter32 {n : ℕ} {l : Letter} {x : ℤ}
    (hn : 0 < n) (h : apply32 (32768 * (n : ℤ)) l = some x) :
    ∃ m : ℕ, 0 < m ∧ x = 32768 * (m : ℤ) ∧ T m = n := by
  cases l with
  | double =>
    have hx : x = 2 * (32768 * (n : ℤ)) := (Option.some.inj h).symm
    refine ⟨2 * n, by omega, ?_, ?_⟩
    · push_cast
      omega
    · unfold T
      split <;> omega
  | inverse =>
    have he := inverse32_exact h
    let m := (2 * n - 1) / 3
    have hm : 3 * m + 1 = 2 * n := by dsimp [m]; omega
    refine ⟨m, by omega, by omega, ?_⟩
    unfold T
    split <;> omega

theorem integral_run32 {n : ℕ} {w : List Letter} {y : ℤ}
    (hn : 0 < n) (h : run32 (32768 * (n : ℤ)) w = some y) :
    ∃ m : ℕ, 0 < m ∧ y = 32768 * (m : ℤ) ∧ T^[w.length] m = n := by
  induction w generalizing n with
  | nil => exact ⟨n, hn, (Option.some.inj h).symm, rfl⟩
  | cons l w ih =>
    cases hl : apply32 (32768 * (n : ℤ)) l with
    | none => simp [run32, hl] at h
    | some x =>
      obtain ⟨c, hc, rfl, hparent⟩ := integral_letter32 hn hl
      obtain ⟨m, hm, hscaled, horbit⟩ := ih hc (by simpa [run32, hl] using h)
      refine ⟨m, hm, hscaled, ?_⟩
      rw [List.length_cons, Function.iterate_succ_apply', horbit, hparent]

theorem no_short_word32 {e : ℕ} {y : ℤ} (he : e < 8)
    (hr : run32 2262323 (List.replicate e Letter.inverse) = some y) (ht : target32 y) :
    False :=
  no_small_tower32 e he (tower_hits_of_target32 hr ht)

private theorem word_shape8 (w : List Letter) :
    (∃ e, w = List.replicate e .inverse) ∨
      ∃ u e, w = u ++ [Letter.double] ++ List.replicate e .inverse := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons l w ih =>
    rcases ih with ⟨e, rfl⟩ | ⟨u, e, rfl⟩
    · cases l with
      | double => exact Or.inr ⟨[], e, rfl⟩
      | inverse => exact Or.inl ⟨e + 1, rfl⟩
    · exact Or.inr ⟨l :: u, e, rfl⟩

theorem tower_normal_form8 {z m : ℕ} {w : List Letter}
    (hz : 0 < z) (hm : (m + 1) % 256 = 0)
    (hw : run (1024 * (z : ℤ)) w = some (1024 * (m : ℤ))) :
    (∃ e < 8, w = List.replicate e .inverse) ∨
      ∃ u, w = u ++ List.replicate 8 .inverse := by
  have cut (e : ℕ) (h : 8 ≤ e) :
      List.replicate e Letter.inverse =
        List.replicate (e - 8) .inverse ++ List.replicate 8 .inverse := by
    conv_lhs => rw [show e = e - 8 + 8 by omega]
    exact List.replicate_add (e - 8) 8 _
  rcases word_shape8 w with ⟨e, rfl⟩ | ⟨p, e, rfl⟩
  · by_cases he : e < 8
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨List.replicate (e - 8) .inverse, cut e (by omega)⟩
  · by_cases he : e < 8
    · obtain ⟨t, ht, hu⟩ := run_split hw
      obtain ⟨q, hq, hl⟩ := run_split ht
      obtain ⟨r, _, hr, _⟩ := integral_run hz hq
      rw [hr] at hl
      have htwo : t = 1024 * (2 * (r : ℤ)) := by
        simp [run, applyLetter] at hl
        omega
      have hrel := tower_relation e hu
      rw [htwo] at hrel
      interval_cases e <;> norm_num [← mul_assoc] at hrel <;> omega
    · refine Or.inr ⟨(p ++ [Letter.double]) ++ List.replicate (e - 8) .inverse, ?_⟩
      rw [cut e (by omega)]
      simp only [List.append_assoc]

theorem residue_witness32 (k threshold : ℕ) (hk : 0 < k) :
    ∃ z : ℕ, threshold < z ∧ z % 3 ≠ 0 ∧
      ∃ a : ℤ, 2262323 = 32768 * (z : ℤ) + 3 ^ k * a := by
  have cop : Nat.Coprime 32768 (3 ^ k) := (by decide : Nat.Coprime 32768 3).pow_right k
  have bez := Nat.gcd_eq_gcd_ab 32768 (3 ^ k)
  rw [cop.gcd_eq_one] at bez
  push_cast at bez
  let u := Nat.gcdA 32768 (3 ^ k)
  let v := Nat.gcdB 32768 (3 ^ k)
  let modl : ℤ := 3 ^ k
  have hb : 1 = 32768 * u + modl * v := bez
  let raw : ℤ := 2262323 * u
  let t : ℤ := (threshold : ℤ) + 1
  let pos : ℤ := raw % modl + modl * t
  have hm : 0 < modl := by dsimp [modl]; positivity
  have hp : (threshold : ℤ) < pos := by
    have hn := Int.emod_nonneg raw (ne_of_gt hm)
    have hmul : 1 * t ≤ modl * t :=
      mul_le_mul_of_nonneg_right (by omega) (by dsimp [t]; positivity)
    dsimp [pos, t] at *
    omega
  let z := pos.toNat
  have hz : (z : ℤ) = pos := Int.toNat_of_nonneg (by omega)
  have hzp : threshold < z := by omega
  let a := 2262323 * v + 32768 * (raw / modl - t)
  have he : (2262323 : ℤ) = 32768 * (z : ℤ) + modl * a := calc
    _ = (2262323 : ℤ) * (32768 * u + modl * v) := by rw [← hb]; ring
    _ = 32768 * raw + modl * (2262323 * v) := by dsimp [raw]; ring
    _ = 32768 * (z : ℤ) + modl * a := by
      rw [hz]
      dsimp [pos, a]
      conv_lhs =>
        rw [show raw = raw % modl + modl * (raw / modl) from
          (Int.emod_add_mul_ediv raw modl).symm]
      ring
  have hunit : z % 3 ≠ 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    dsimp [modl] at he
    rw [pow_succ] at he
    have hdiv : (2262323 : ℤ) % 3 = (32768 * (z : ℤ)) % 3 := by
      rw [he]
      have hr : (3 : ℤ) ^ j * 3 * a = 3 * ((3 : ℤ) ^ j * a) := by ring
      rw [hr]
      omega
    omega
  exact ⟨z, hzp, hunit, a, he⟩

theorem scan8_a : scan bad8 1 400 20479 62208 0 500 = true := by decide +kernel
theorem scan8_b : scan bad8 1 400 20479 62208 500 500 = true := by decide +kernel
theorem scan8_c : scan bad8 1 400 20479 62208 1000 473 = true := by decide +kernel

theorem scan8 : scan bad8 1 400 20479 62208 0 1473 = true := by
  have hab := scan_append 500 500 0 scan8_a scan8_b
  exact scan_append 1000 473 0 hab scan8_c

theorem avoid8 : ∀ m, m % 62208 = 20479 → m ≤ 91624547 → ∀ i, bad8 (T^[i] m) = false := by
  intro m hm hcap
  have small : ∀ n ≤ 1, Avoids bad8 n :=
    avoids_at_base (by decide) (by decide) (by decide)
  have hj : m / 62208 < 1473 := by omega
  have hc := scan_sound 1473 0 scan8 (m / 62208) hj
  have hmeq : 20479 + 62208 * (0 + m / 62208) = m := by omega
  rw [hmeq] at hc
  exact check_sound small 400 m hc

private theorem res256 {m p : ℕ}
    (h : 2 ^ 8 * (32768 * (p : ℤ) + 32768) = 3 ^ 8 * (32768 * (m : ℤ) + 32768)) :
    (m + 1) % 256 = 0 := by
  norm_num at h
  omega

private theorem res243 {m : ℕ} (h : (32768 * (m : ℤ) - 67 * 32768) % 243 = 0) :
    m % 243 = 67 := by
  omega

private theorem cap_of_price {m : ℕ} (h : 4 * (32768 * (m : ℤ)) ≤ 27 * 196609 * 2262323) :
    m ≤ 91624547 := by
  omega

private theorem slice_of {m : ℕ} (h2 : (m + 1) % 256 = 0) (h3 : m % 243 = 67) :
    m % 62208 = 20479 := by
  omega

set_option maxHeartbeats 2000000 in
theorem no_normalized_word32
    {u : List Letter} {y : ℤ}
    (hr : run32 2262323 (u ++ List.replicate 8 Letter.inverse) = some y)
    (ht : target32 y) (hprice : 4 * y ≤ 27 * 196609 * 2262323) : False := by
  by_cases hshort : u.length < 15
  · obtain ⟨x, hu, hlast⟩ := run32_split hr
    exact no_partial_tower32 u.length hshort x (run32_mem_front hu)
      (tower_hits_of_target32 hlast ht)
  · let pre := u.take 15
    let post := u.drop 15
    have hsplit : pre ++ post = u := List.take_append_drop _ _
    have hlen : pre.length = 15 := by
      simp [pre, List.length_take, Nat.min_eq_left (by omega : 15 ≤ u.length)]
    rw [← hsplit, List.append_assoc] at hr
    obtain ⟨x, hrpre, hrpost⟩ := run32_split hr
    have hmemb := run32_mem_front hrpre
    rw [hlen] at hmemb
    obtain ⟨n, hn, hpos, hscaled⟩ := fifteen_is_integral x hmemb
    rw [hscaled] at hrpost
    obtain ⟨m, hm, hym, hhit⟩ := integral_run32 hpos hrpost
    obtain ⟨z, hpost, hlast⟩ := run32_split hrpost
    obtain ⟨p, hp, hzp, _⟩ := integral_run32 hpos hpost
    have hrel := tower_relation32 8 hlast
    rw [hzp, hym] at hrel
    have ht2 : (m + 1) % 256 = 0 := res256 hrel
    have ht3 : m % 243 = 67 := by
      unfold target32 at ht
      rw [hym] at ht
      exact res243 ht
    have hcap : m ≤ 91624547 := by
      rw [hym] at hprice
      exact cap_of_price hprice
    have habs := avoid8 m (slice_of ht2 ht3) hcap
      (post ++ List.replicate 8 Letter.inverse).length
    rw [hhit] at habs
    have hbad : bad8 n = true := bad8_of_mem n hn
    simp [hbad] at habs

set_option maxHeartbeats 1000000 in
/-- Refined-price obstruction at every depth E at least eight: no finite menu of
refined-affordable predecessor words covers every large 3-adic unit. -/
theorem no_finite_refined_menu
    (E threshold : ℕ) (hE : 8 ≤ E) (ws : List (List Letter)) :
    ¬ (∀ z : ℕ, threshold < z → z % 3 ≠ 0 →
      ∃ w ∈ ws, refinedAffordable w ∧ ∃ m : ℕ, m % 243 = 67 ∧ (m + 1) % (2 ^ E) = 0 ∧
        run (1024 * (z : ℤ)) w = some (1024 * (m : ℤ))) := by
  intro cover
  obtain ⟨z, hz, hzunit, a, ha⟩ :=
    residue_witness32 (precision ws) threshold (by have h := precision_min ws; omega)
  obtain ⟨w, hw, hp, m, hm3, hmE, hr⟩ := cover z hz hzunit
  have hm8 : (m + 1) % 256 = 0 := by
    have hd : 2 ^ E ∣ m + 1 := Nat.dvd_of_mod_eq_zero hmE
    have hb : (256 : ℕ) ∣ 2 ^ E := by
      have := Nat.pow_dvd_pow 2 hE
      simpa using this
    exact Nat.mod_eq_zero_of_dvd (dvd_trans hb hd)
  have hr32 : run32 (32768 * (z : ℤ)) w = some (32768 * (m : ℤ)) := by
    have hs := run32_scale (1024 * (z : ℤ)) w
    rw [hr] at hs
    have e1 : (32 : ℤ) * (1024 * (z : ℤ)) = 32768 * (z : ℤ) := by ring
    have e2 : (32 : ℤ) * (1024 * (m : ℤ)) = 32768 * (m : ℤ) := by ring
    rw [e1] at hs
    simpa [e2] using hs
  have hprec := precision_of_mem hw
  let d := precision ws - (w.length + 5)
  have hd : precision ws = w.length + 5 + d := by dsimp [d]; omega
  rw [hd, pow_add, mul_assoc] at ha
  obtain ⟨b, hb⟩ := translate_word32 hr32 5 (3 ^ d * a)
  rw [← ha] at hb
  have ht : target32 (32768 * (m : ℤ) + 3 ^ 5 * b) := by
    unfold target32
    norm_num
    omega
  rcases tower_normal_form8 (by omega : 0 < z) hm8 hr with ⟨e, he, rfl⟩ | ⟨u, rfl⟩
  · exact no_short_word32 he hb ht
  · exact no_normalized_word32 hb ht (price_at_witness32 hp hb)

#print axioms no_finite_refined_menu

end CollatzConjecture.DeepSliceRefinedWitness
