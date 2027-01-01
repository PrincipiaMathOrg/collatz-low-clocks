import Collatz.Community.Ledger.FourBound
import Collatz.Community.Ledger.CommonLimit

/-!
# The single deletion estimate through 1.403 M

See Principia note n-ed8cc82b1d. The common slope is obtained from
one collision. A prefix counted modulo powers of three supplies the
second saving in the short terminal case.
-/
/-! # Congruences for mixed suffixes

Here the first a bits are displacement digits and the later bits represent
ordinary steps. The recovered or stored suffix may meet both alphabets.
-/

namespace CollatzConjecture.CutLabel
open CrossWord WidePrefix FitsBinarySuffix FitsShortEncoding

private theorem recover_off {a m : ℕ} {v w : List Bool}
    (len : v.length = w.length) (le : m ≤ v.length) (eq : cnt a v = cnt a w)
    (hd : (2:ℤ)^m ∣ off a v - off a w) :
    terminal m v = terminal m w := by
  induction m generalizing v w with
  | zero => simp [terminal]
  | succ m ih =>
    cases v using List.reverseRecOn with
    | nil => simp at le
    | append_singleton v b =>
      cases w using List.reverseRecOn with
      | nil => simp at len
      | append_singleton w c =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff,
          Nat.add_le_add_iff_right] at len le
        rw [pow_succ'] at hd
        have even := (dvd_mul_right _ _).trans hd
        have same : b = c := by
          have h : b = false ↔ c = false := by
            rw [← CrossParity.last_bit a v, ← CrossParity.last_bit a w]
            exact ⟨fun h => (dvd_sub_right h).mp even, fun h => (dvd_sub_left h).mp even⟩
          cases b <;> cases c <;> simp_all
        subst c
        rw [cnt_append, cnt_append, len, Nat.add_right_cancel_iff] at eq
        rw [off_append, off_append, eq, ← len, List.length_singleton, pow_one,
          add_sub_add_right_eq_sub, ← mul_sub] at hd
        have prev := ih len le eq
          ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hd)
        simp only [terminal, List.length_append, List.length_singleton,
          Nat.add_sub_add_right, List.drop_append, Nat.sub_le, Nat.sub_eq_zero_of_le,
          List.drop_zero] at prev ⊢
        rw [prev]

theorem off_iff {a m : ℕ} {v w : List Bool}
    (len : v.length = w.length) (le : m ≤ v.length) (eq : cnt a v = cnt a w) :
    (2:ℤ)^m ∣ off a v - off a w ↔ terminal m v = terminal m w := by
  refine ⟨recover_off len le eq, fun h => ?_⟩
  rw [terminal, terminal, ← len] at h
  have t := CrossTrim.trim (Nat.sub_le v.length m) (le_refl _) len.le h eq
  rw [List.take_length, len, List.take_length, ← len, Nat.sub_sub_self le] at t
  exact ⟨_, t⟩

variable {a N r k m : ℕ} {d e v w : List Bool}
  {A B C D u u' : ℤ}

/-- The displacement is fixed by its digits. At fixed a and N the leading
term 2^(N-a) cancels from the difference, even for m>N-a. -/
theorem price_iff (hd : d.length = a) (he : e.length = a)
    (lv : a+v.length = N) (lw : a+w.length = N)
    (ct : v.count true = w.count true) (le : m ≤ N) :
    (2:ℤ)^m ∣ P v (bits d) - P w (bits e) ↔
      terminal m (d ++ v) = terminal m (e ++ w) := by
  have ld : (d ++ v).length = N := by rw [List.length_append,hd,lv]
  have le' : (e ++ w).length = N := by rw [List.length_append,he,lw]
  have eq : cnt a (d ++ v) = cnt a (e ++ w) := by
    rw [cnt, cnt, ← hd, List.drop_left, hd, ← he, List.drop_left, ct]
  rw [← CrossTrim.full, ← CrossTrim.full, ld, le', hd, he, add_sub_add_left_eq_sub]
  exact off_iff (ld.trans le'.symm) (le.trans_eq ld.symm) eq

/-- Within a coded group the last m raw bits determine the residue of the
label modulo 2^m, and conversely when B is odd. -/
theorem code_iff (hd : d.length = a) (he : e.length = a)
    (lv : a+v.length = N) (lw : a+w.length = N)
    (ct : v.count true = w.count true) (mn : m ≤ N) (mk : m ≤ k)
    (odd : ¬ (2:ℤ) ∣ B)
    (c : Code r k A B C u (bits d) v) (c' : Code r k A B D u' (bits e) w) :
    (2:ℤ)^m ∣ C-D ↔ terminal m (d ++ v) = terminal m (e ++ w) := by
  rw [← price_iff hd he lv lw ct mn]
  have h : (2:ℤ)^m ∣ (C-D) * 3^r + B * (P v (bits d) - P w (bits e)) := by
    have ident : (C-D) * 3^r + B * (P v (bits d) - P w (bits e)) =
        2^k * (A * (u-u')) := by
      unfold Code at c c'
      linear_combination c' - c
    rw [ident]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ mk) _
  constructor
  · intro hc
    exact Int.prime_two.pow_dvd_of_dvd_mul_left _ odd
      ((dvd_add_right (dvd_mul_of_dvd_left hc _)).mp h)
  · intro hp
    have div := (dvd_add_left (dvd_mul_of_dvd_right hp _)).mp h
    rw [mul_comm] at div
    exact Int.prime_two.pow_dvd_of_dvd_mul_left _
      (fun h => (by decide : ¬ (2:ℤ) ∣ 3) (Int.prime_two.dvd_of_dvd_pow h)) div

end CollatzConjecture.CutLabel

/-! # Short codes with a mixed terminal string

The slope and the deletion length may have been chosen on a larger set.
The count applies on any subset retaining the same deletion injectivity.
-/

namespace CollatzConjecture.CutLabel

open WidePrefix FitsBinaryFamily FitsBinarySuffix FitsShortEncoding Finset

variable {ι : Type*} {U : Finset ι} {H N a M r x J m : ℕ} {R A B : ℤ}
    {digits w : ι → List Bool} {u : ι → ℤ}

theorem count (pos : 0 ≤ R) (xJ : x ≤ J) (fits : J ≤ N)
    (le : m ≤ N-J) (next : 2^x*(3:ℤ)^M ≤ 2^(J+m+1))
    (scale : (2:ℤ)^N ≤ 3^r) (odd : ¬ (2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1))) :
    U.card ≤ (U.image fun i => middle x J (digits i ++ w i)).card *
      (U.image fun i => terminal m (digits i ++ w i)).card * (1 + 8 * R.toNat) := by
  have codes : ∀ i ∈ U, ∃ c, Code r (N-J) A B c (u i) (bits (digits i)) (w i) := by
    intro i hi
    obtain ⟨len,_,_,legal,_⟩ := records i hi
    rw [← len, ← Nat.add_assoc] at legal
    exact FitsBinarySuffix.encode (by omega : J + (N-J) = a + (w i).length) slope legal
  choose! C coded using codes
  let raw (i : ι) := digits i ++ w i
  let mid (i : ι) := middle x J (raw i)
  let tail (i : ι) := terminal m (raw i)
  let key (i : ι) := (mid i, tail i)
  let keys := U.image mid ×ˢ U.image tail
  have maps : (U : Set ι).MapsTo key keys := fun _ hi =>
    mem_product.mpr ⟨mem_image_of_mem mid hi, mem_image_of_mem tail hi⟩
  have assemble (i : ι) (hi : i ∈ U) :
      (raw i).drop (x-1) = mid i ++ terminal (N-J) (raw i) := by
    have len : (raw i).length = N := by
      unfold raw
      rw [List.length_append,
        width i hi, (records i hi).1]
    have h := List.take_append_drop (J-(x-1)) ((raw i).drop (x-1))
    rw [List.drop_drop, Nat.add_sub_of_le (by omega : x-1 ≤ J)] at h
    rw [terminal, len, Nat.sub_sub_self fits]
    exact h.symm
  have residue (i : ι) (hi : i ∈ U) (j : ι) (hj : j ∈ U) (k : ℕ) (hk : k ≤ N-J) :
      (2:ℤ)^k ∣ C i - C j ↔ terminal k (raw i) = terminal k (raw j) :=
    code_iff (width i hi) (width j hj) (records i hi).1 (records j hj).1
      ((records i hi).2.1.trans (records j hj).2.1.symm) (by omega) hk odd
      (coded i hi) (coded j hj)
  calc
    _ = ∑ p ∈ keys, (U.filter fun i => key i = p).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _ ∈ keys, (1 + 8 * R.toNat) := by
      refine sum_le_sum fun p _ => ?_
      let F := U.filter fun i => key i = p
      have inj : (F : Set ι).InjOn C := by
        intro i hi j hj eq
        obtain ⟨hi,ki⟩ := mem_filter.mp hi
        obtain ⟨hj,kj⟩ := mem_filter.mp hj
        have same : mid i = mid j := congrArg Prod.fst (ki.trans kj.symm)
        have rest := (residue i hi j hj (N-J) le_rfl).mp (by rw [eq,sub_self]; exact dvd_zero _)
        apply delete hi hj
        change (raw i).drop (x-1) = (raw j).drop (x-1)
        rw [assemble i hi, assemble j hj, same, rest]
      have bound : (((F.image C).card:ℤ)-1) * 2^(J+m) ≤ 4*R*2^x*3^M := by
        rw [show (4:ℤ)*R*2^x*3^M = 2*(2*R*2^x*3^M) by ring]
        apply FitsBinarySpacing.interval (by positivity)
        · intro c hc
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
          obtain ⟨hi,_⟩ := mem_filter.mp hi
          obtain ⟨_,_,hu,_,pw⟩ := records i hi
          exact FitsBinaryRange.bound (by omega : J+(N-J)=N) scale (coded i hi) hu ca cb pw
        · intro c hc d hd
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
          obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
          obtain ⟨hi,ki⟩ := mem_filter.mp hi
          obtain ⟨hj,kj⟩ := mem_filter.mp hj
          exact (residue i hi j hj m le).mpr (congrArg Prod.snd (ki.trans kj.symm))
      rw [card_image_of_injOn inj] at bound
      have q := (Int.le_ediv_iff_mul_le (by positivity : (0:ℤ) < 2^(J+m))).mpr bound
      change F.card ≤ 1 + 8 * R.toNat
      refine le_trans ?_ (labelBound_le pos next)
      unfold labelBound
      omega
    _ = _ := by simp [keys, mid, tail, raw]

/-- The true-bit count dominates the count of actual ordinary odds, even
when the terminal string contains part of the displacement. -/
theorem tail_gain {d v : List Bool} {s : ℝ} (hs : 0 ≤ s)
    (le : m ≤ d.length + v.length)
    (scale : (2:ℝ)^(d.length+v.length) ≤ 3^v.count true)
    (cap : ∀ j ≤ v.length, (3:ℝ)^(v.take j).count true ≤ 2^s * 2^(d.length+j)) :
    (2:ℝ)^m ≤ 2^s * 3^(terminal m (d ++ v)).count true := by
  rcases le_total m v.length with h|h
  · have same : terminal m (d ++ v) = terminal m v := by
      rw [terminal, terminal, List.length_append, List.drop_append,
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        show d.length+v.length-m-d.length = v.length-m by omega]
    rw [same]
    exact FitsBinaryTerminalGain.gain h scale cap
  have inc : v.count true ≤ (terminal m (d ++ v)).count true := by
    rw [terminal, List.length_append, List.drop_append, List.count_append,
      Nat.sub_eq_zero_of_le (by omega : d.length + v.length - m ≤ d.length), List.drop_zero]
    exact Nat.le_add_left _ _
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) le).trans
    (scale.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) inc).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) hs))))

theorem tail_cost {s : ℝ} (hs : 0 ≤ s) (le : m ≤ N)
    (scale : (2:ℤ)^N ≤ 3^r)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^s * 2^(a+j)) :
    ((U.image fun i => terminal m (digits i ++ w i)).card:ℝ) ≤
      (3:ℝ)^(0.5994*(m:ℝ)+0.3057*s) := by
  apply FitsBinaryTailCost.sharp_real hs
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    rw [terminal, List.length_drop, List.length_append, width i hi, (records i hi).1,
      Nat.sub_sub_self le]
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    apply tail_gain hs
    · rwa [width i hi, (records i hi).1]
    · rw [width i hi,(records i hi).1,(records i hi).2.1]
      exact_mod_cast scale
    · rw [width i hi]
      exact cap i hi

end CollatzConjecture.CutLabel

/-! # The first collision after initial deletion

Fix the padded length N, the number a of displacement digits and the
ordinary odd count r. A first collision determines an odd numerator by
parity alone. No artificial-digit boundary enters the slope calculation.
-/

namespace CollatzConjecture.CutLabel

open WidePrefix FitsBinaryFamily FitsBinarySuffix FitsShortEncoding Finset

variable {ι : Type*} {U : Finset ι} {H N a M r x q : ℕ} {R : ℤ}
    {digits w : ι → List Bool} {u : ι → ℤ}

private theorem first {v : ι → List Bool}
    (init : (U : Set ι).InjOn v)
    (coll : ¬ (U : Set ι).InjOn (fun i => (v i).drop q)) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ q ∧
      (∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ (v i).drop x = (v j).drop x) ∧
      (U : Set ι).InjOn (fun i => (v i).drop (x-1)) := by
  classical
  let bad (n : ℕ) := ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ (v i).drop n = (v j).drop n
  have hit : bad q := by
    by_contra h
    apply coll
    intro i hi j hj eq
    exact Classical.byContradiction fun ne => h ⟨i,hi,j,hj,ne,eq⟩
  have some : ∃ n, bad n := ⟨q,hit⟩
  have chosen := Nat.find_spec some
  have pos : 1 ≤ Nat.find some := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨i,hi,j,hj,diff,eq⟩ := chosen
    rw [h, List.drop_zero, List.drop_zero] at eq
    exact diff (init hi hj eq)
  refine ⟨_,pos,Nat.find_min' some hit,chosen,?_⟩
  intro i hi j hj eq
  by_contra ne
  exact Nat.find_min some (Nat.sub_lt pos Nat.one_pos) ⟨i,hi,j,hj,ne,eq⟩

private theorem cancel_two {n : ℕ} {z : ℤ}
    (h : (3:ℤ)^r ∣ 2^n * z) : (3:ℤ)^r ∣ z :=
  Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun h => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h)) h

private theorem amount {v d : List Bool} {z : ℤ}
    (h : Record H N a M r R z (bits d) v) :
    0 ≤ P v (bits d) ∧ P v (bits d) ≤ R*2^N := by
  refine ⟨?_, (le_abs_self _).trans h.2.2.2.2⟩
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg zero_le_one (bits_bounds d).1))
    (FitsWindowDeterminant.offset_bounds v).1

private theorem injective (mr : (3:ℤ)^M ≤ 3^r)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (small : ∀ i ∈ U, 0 < u i ∧ u i < (3:ℤ)^M)
    (lift : (U : Set ι).InjOn u) :
    (U : Set ι).InjOn (fun i => digits i ++ w i) := by
  intro i hi j hj same
  apply lift hi hj
  have eq : P (w i) (bits (digits i)) = P (w j) (bits (digits j)) := by
    have e := same
    change digits i ++ w i = digits j ++ w j at e
    rw [← CrossTrim.full, ← CrossTrim.full, e, width i hi, width j hj]
  have hd := dvd_sub (records i hi).2.2.2.1 (records j hj).2.2.2.1
  rw [eq, sub_sub_sub_cancel_right, ← mul_sub] at hd
  have div := (dvd_abs _ _).mpr (cancel_two hd)
  have bound : |u i-u j| < (3:ℤ)^r := by
    rw [abs_lt]
    have := small i hi
    have := small j hj
    omega
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (Int.eq_zero_of_dvd_of_nonneg_of_lt (abs_nonneg _) bound div))

private theorem pair {i j : ι} (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (hx : 1 ≤ x) (xn : x ≤ N)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (same : (digits i ++ w i).drop x = (digits j ++ w j).drop x)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1))) :
    ∃ A : ℤ, (¬ (2:ℤ) ∣ A) ∧ |A| ≤ R*2^x ∧
      (3:ℤ)^r ∣ 2^(H+x)*(u i - u j)-A := by
  have ri := records i hi
  have rj := records j hj
  have iff_cut (k : ℕ) (hn : k ≤ N) :
      (2:ℤ)^(N-k) ∣ P (w i) (bits (digits i)) - P (w j) (bits (digits j)) ↔
        (digits i ++ w i).drop k = (digits j ++ w j).drop k := by
    rw [price_iff (width i hi) (width j hj) ri.1 rj.1
      (ri.2.1.trans rj.2.1.symm) (Nat.sub_le N k)]
    rw [terminal, terminal, List.length_append, List.length_append,
      width i hi, width j hj, ri.1, rj.1, Nat.sub_sub_self hn]
  obtain ⟨A,hA⟩ := (iff_cut x xn).mpr same
  refine ⟨A, ?_, ?_, ?_⟩
  · intro even
    apply ne
    apply delete hi hj
    apply (iff_cut (x-1) (by omega)).mp
    rw [hA, show N-(x-1) = N-x+1 by omega, pow_succ]
    exact mul_dvd_mul_left _ even
  · have bounds : |P (w i) (bits (digits i)) - P (w j) (bits (digits j))| ≤ R*2^N := by
      have := amount ri
      have := amount rj
      rw [abs_le]
      omega
    rw [hA, abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(N-x))] at bounds
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 2^(N-x) by positivity)
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel xn]
    exact bounds
  · have hd := dvd_sub ri.2.2.2.1 rj.2.2.2.1
    have factor : 2^(H+N)*(u i - u j) - (2:ℤ)^(N-x)*A =
        2^(N-x)*(2^(H+x)*(u i-u j)-A) := by
      rw [mul_sub (2^(N-x) : ℤ), ← mul_assoc, ← pow_add, show N-x+(H+x)=H+N by omega]
    rw [sub_sub_sub_comm, ← mul_sub, hA, factor] at hd
    exact cancel_two hd

/-- Normalize the lift difference while keeping the odd numerator unchanged. -/
theorem slope {t A : ℤ} (sm : |t| < (3:ℤ)^M) (ne : t ≠ 0)
    (lo : 2^x*(3:ℤ)^M ≤ 2^N) (congr : (3:ℤ)^r ∣ 2^(H+x)*t-A) :
    ∃ J m : ℕ, ∃ B : ℤ, x ≤ J ∧ J ≤ N ∧ m ≤ N-J ∧
      (2:ℤ)^(J+m) ≤ 2^x*3^M ∧ 2^x*(3:ℤ)^M < 2^(J+m+1) ∧
      (¬ (2:ℤ) ∣ B) ∧ |B| * 2^J ≤ 2^x*(3:ℤ)^M ∧ (3:ℤ)^r ∣ 2^(H+J)*B-A := by
  obtain ⟨B,ht,odd⟩ :=
    (Int.prime_two.finiteMultiplicity_iff_ne_zero.mpr ne).exists_eq_pow_mul_and_not_dvd
  let J := x + multiplicity 2 t
  have cb : |B| * 2^J ≤ 2^x * (3:ℤ)^M := by
    have h : |t| = 2^(multiplicity 2 t) * |B| := by
      calc
        _ = |2^(multiplicity 2 t) * B| := congrArg abs ht
        _ = _ := by rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 2^(multiplicity 2 t))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left sm.le (by positivity : (0:ℤ) ≤ 2^x))
    unfold J
    rw [h, pow_add]
    exact le_of_eq (by ring)
  have hn : B ≠ 0 := fun h => odd (h.symm ▸ dvd_zero _)
  have room : (2:ℤ)^J ≤ 2^x * 3^M :=
    (le_mul_of_one_le_left (by positivity) (show (1:ℤ) ≤ |B| by
      have := abs_pos.mpr hn
      omega)).trans cb
  have fits := (pow_le_pow_iff_right₀ (by norm_num : (1:ℤ)<2)).mp (room.trans lo)
  obtain ⟨m,le,low,high⟩ := exists_length room lo
  refine ⟨J,m,B,Nat.le_add_right _ _,fits,le,low,high,odd,cb,?_⟩
  rw [ht, ← mul_assoc, ← pow_add, Nat.add_assoc] at congr
  exact congr

/-- Either the last N-q bits identify every record, or the first failed
deletion supplies a common slope. The deletion one bit shorter remains
injective on U, hence also on any subset used in a subsequent count. -/
theorem encode (scale : (2:ℤ)^N ≤ 3^r) (cut : q ≤ N) (room : 2^q * (3:ℤ)^M ≤ 2^N)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (small : ∀ i ∈ U, 0 < u i ∧ u i < (3:ℤ)^M)
    (lift : (U : Set ι).InjOn u) :
    (U : Set ι).InjOn (fun i => (digits i ++ w i).drop q) ∨
      ∃ x J m : ℕ, ∃ A B : ℤ, 1 ≤ x ∧ x ≤ q ∧ x ≤ J ∧ J ≤ N ∧ m ≤ N-J ∧
        (2:ℤ)^(J+m) ≤ 2^x*3^M ∧ 2^x*(3:ℤ)^M < 2^(J+m+1) ∧
        (¬ (2:ℤ) ∣ A) ∧ (¬ (2:ℤ) ∣ B) ∧ |A| ≤ R*2^x ∧
        |B| * 2^J ≤ 2^x*(3:ℤ)^M ∧ (3:ℤ)^r ∣ 2^(H+J)*B-A ∧
        (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1)) := by
  by_cases direct : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop q)
  · exact Or.inl direct
  have mr : (3:ℤ)^M ≤ 3^r :=
    (le_mul_of_one_le_left (by positivity : (0:ℤ) ≤ 3^M)
      (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n := q))).trans (room.trans scale)
  obtain ⟨x,hx,xq,⟨i,hi,j,hj,ne,same⟩,delete⟩ :=
    first (injective mr records width small lift) direct
  obtain ⟨A,oddA,ca,congr⟩ := pair hi hj ne hx (xq.trans cut) records width same delete
  have sm : |u i - u j| < (3:ℤ)^M := by
    rw [abs_lt]
    have := small i hi
    have := small j hj
    omega
  have distinct : u i - u j ≠ 0 := sub_ne_zero.mpr (fun eq => ne (lift hi hj eq))
  have lo : 2^x*(3:ℤ)^M ≤ 2^N :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) xq)
      (by positivity : (0:ℤ) ≤ 3^M)).trans room
  obtain ⟨J,m,B,xJ,fits,le,low,high,oddB,cb,relation⟩ := slope sm distinct lo congr
  exact Or.inr ⟨x,J,m,A,B,hx,xq,xJ,fits,le,low,high,oddA,oddB,ca,cb,relation,delete⟩

end CollatzConjecture.CutLabel

/-! # Choosing the initial cut and bounding injective deletion -/

namespace CollatzConjecture.CutLabel

open WidePrefix FitsBinaryFamily FitsShortEncoding Finset Real CrossLog

variable {ι : Type*} {U : Finset ι} {H N a M r q : ℕ} {R : ℤ}
    {digits w : ι → List Bool} {u : ι → ℤ}

/-- Keep the least number of bits T with 3^M ≤ 2^T. The case T=N is allowed. -/
theorem choose_q (long : M < r) (pad : (3:ℤ)^r < 2^(N+1)) :
    ∃ q : ℕ, q ≤ N ∧ 2^q * (3:ℤ)^M ≤ 2^N ∧ ((N-q:ℕ):ℝ) ≤ 1.585*M+1 := by
  have h : (3:ℤ)^M ≤ 2^N := by
    have hmr := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 3) (show M+1 ≤ r from long)
    rw [pow_succ] at hmr pad
    linarith only [hmr, pad, show 0 ≤ (3:ℤ)^M by positivity]
  let T := Nat.clog 2 (3^M)
  have hT : T ≤ N := Nat.clog_le_of_le_pow (by exact_mod_cast h : (3:ℕ)^M ≤ 2^N)
  refine ⟨N-T, Nat.sub_le _ _, ?_, ?_⟩
  · have up : (3:ℤ)^M ≤ 2^T := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (3^M)
    exact (mul_le_mul_of_nonneg_left up (by positivity : (0:ℤ) ≤ 2^(N-T))).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel hT])
  · let L := Nat.log 2 (3^M)
    have tl : T ≤ L+1 := Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^M)).le
    have low : (2:ℝ)^L ≤ 3^M := by
      exact_mod_cast Nat.pow_log_le_self 2 (show (3:ℕ)^M ≠ 0 by positivity)
    have logle := log_le_log (by positivity) low
    rw [log_pow, log_pow] at logle
    have bound : (L:ℝ) ≤ CrossNumerics.lam * M := by
      rw [CrossNumerics.lam, div_mul_eq_mul_div, le_div_iff₀ (log_pos (by norm_num))]
      linarith only [logle]
    have top := mul_le_mul_of_nonneg_right CrossNumerics.lam_bounds.2
      (Nat.cast_nonneg (α := ℝ) M)
    rw [Nat.sub_sub_self hT]
    refine (Nat.cast_le.mpr tl).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [bound, top, Nat.cast_nonneg (α := ℝ) M]

theorem direct_rate (big : 10^9 ≤ M) (length : ((N-q:ℕ):ℝ) ≤ 1.585*M+1)
    (scale : (2:ℤ)^N ≤ 3^r)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^(beta + 0.0000000002*(M:ℝ)) * 2^(a+j))
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop q)) :
    (U.card:ℝ) ≤ (3:ℝ)^(0.951*(M:ℝ)) := by
  have blo : 0 ≤ beta := by
    change 0 ≤ CrossNumerics.lam - 1
    linarith only [CrossNumerics.lam_bounds.1]
  have bhi : beta ≤ 0.584963 := by
    change CrossNumerics.lam - 1 ≤ 0.584963
    linarith only [CrossNumerics.lam_bounds.2]
  have eq (i : ι) (hi : i ∈ U) :
      terminal (N-q) (digits i ++ w i) = (digits i ++ w i).drop q := by
    have len : (digits i ++ w i).length = N := by rw [List.length_append,width i hi,(records i hi).1]
    rw [terminal, len]
    rcases le_total q N with cut|cut
    · rw [Nat.sub_sub_self cut]
    rw [Nat.sub_eq_zero_of_le cut,Nat.sub_zero, List.drop_eq_nil_of_le len.le,
      List.drop_eq_nil_of_le (len.le.trans cut)]
  have inj : (U : Set ι).InjOn (fun i => terminal (N-q) (digits i ++ w i)) := by
    intro i hi j hj h
    exact delete hi hj ((eq i hi).symm.trans (h.trans (eq j hj)))
  have count := tail_cost (by positivity : 0 ≤ beta + 0.0000000002*(M:ℝ))
    (Nat.sub_le N q) scale records width cap
  rw [card_image_of_injOn inj] at count
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  refine count.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  linarith only [length,bhi,hm]

theorem direct (big : 10^9 ≤ M) (length : ((N-q:ℕ):ℝ) ≤ 1.585*M+1)
    (scale : (2:ℤ)^N ≤ 3^r)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^(beta + 0.0000000002*(M:ℝ)) * 2^(a+j))
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop q)) :
    (U.card:ℝ) ≤ 25*(M:ℝ)*(3:ℝ)^(0.9999999975*(M:ℝ)) := by
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  refine (direct_rate big length scale records width cap delete).trans
    (le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith only [hm])))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm])

end CollatzConjecture.CutLabel

/-!
# A count from the first d bits of a crossing record

A common length-d prefix fixes the lift modulo one power of 3 per ordinary
odd step in the prefix. If at most 0.3908d positions are artificial or
ordinary doubles, split the cost at the integer floor of that bound. The
weighted count then applies to all prefixes at once, including prefixes
with different numbers of ordinary odds.
-/

namespace CollatzConjecture.CutPrefix

open FitsBinaryFamily CrossWord Finset

variable {H N a M r d : ℕ} {R : ℤ}

theorem prefix_count {digits word : List Bool} (width : digits.length = a) :
    cnt a ((digits ++ word).take d) = (word.take (d-a)).count true := by
  have e : (digits ++ word).drop a = word := by rw [← width, List.drop_left]
  rw [cnt, List.drop_take, e]

/-- Congruence in terms of the actual augmented strings. A cut in the
artificial part contributes the trivial modulus 1. -/
theorem prefix_dvd {v w : List Bool} {u z : ℤ}
    (len : v.length = w.length)
    (l : (3:ℤ)^r ∣ 2^(H+N)*u - (2^(N-a) + off a v))
    (h : (3:ℤ)^r ∣ 2^(H+N)*z - (2^(N-a) + off a w))
    (hc : cnt a (v.take d) ≤ r) (eq : v.take d = w.take d) :
    (3:ℤ)^cnt a (v.take d) ∣ u - z := by
  have tail : (3:ℤ)^cnt a (v.take d) ∣ off a v - off a w := by
    have hv := congrArg (off a) (List.take_append_drop d v)
    have hw := congrArg (off a) (List.take_append_drop d w)
    rw [off_append, List.length_drop] at hv
    rw [off_append, List.length_drop, ← len, ← eq] at hw
    rw [← hv, ← hw, add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_right _ _
  have diff := (pow_dvd_pow (3:ℤ) hc).trans (dvd_sub l h)
  rw [sub_sub_sub_comm, add_sub_add_left_eq_sub, ← mul_sub] at diff
  exact Int.prime_three.pow_dvd_of_dvd_mul_left _
    (fun e => (by decide : ¬ (3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow e))
    ((dvd_sub_left tail).mp diff)

/-- Literal congruence for records with agreeing augmented prefixes. -/
theorem prefix_mod {digits digits' word word' : List Bool} {u z : ℤ}
    (hu : Record H N a M r R u (WidePrefix.bits digits) word)
    (hz : Record H N a M r R z (WidePrefix.bits digits') word')
    (wa : digits.length = a) (wb : digits'.length = a)
    (eq : (digits ++ word).take d = (digits' ++ word').take d) :
    u ≡ z [ZMOD (3:ℤ)^(word.take (d-a)).count true] := by
  obtain ⟨lu,cu,_,hx,_⟩ := hu
  obtain ⟨lz,_,_,hy,_⟩ := hz
  have lx : (digits ++ word).length = N := by rw [List.length_append, wa, lu]
  have ly : (digits' ++ word').length = N := by rw [List.length_append, wb, lz]
  rw [← CrossTrim.full, wa, lx] at hx
  rw [← CrossTrim.full, wb, ly] at hy
  have hc : cnt a ((digits ++ word).take d) ≤ r := by
    rw [prefix_count wa]
    have h := congrArg (List.count true) (List.take_append_drop (d-a) word)
    rw [List.count_append, cu] at h
    omega
  rw [← prefix_count wa]
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (prefix_dvd (lx.trans ly.symm) hx hy hc eq))

variable {ι : Type*} {U : Finset ι} {digits word : ι → List Bool}

/-- A fixed residue permits at most 3^(M−m) lifts. -/
theorem fiber {m : ℕ} {u : ι → ℤ} (hm : m ≤ M)
    (small : ∀ i ∈ U, 0 ≤ u i ∧ u i < 3^M)
    (inj : (U : Set ι).InjOn u)
    (agree : ∀ i ∈ U, ∀ j ∈ U, u i ≡ u j [ZMOD (3:ℤ)^m]) :
    U.card ≤ 3^(M-m) := by
  rw [← card_range (n := 3^(M-m))]
  apply card_le_card_of_injOn (fun i => (u i).toNat / 3^m)
  · intro i hi
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hm,
      Int.toNat_lt (small i hi).1]
    simpa using (small i hi).2
  · intro i hi j hj eq
    have hc : (u i).toNat ≡ (u j).toNat [MOD 3^m] := by
      rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg (small i hi).1,
        Int.toNat_of_nonneg (small j hj).1]
      simpa using agree i hi j hj
    have h := Nat.mod_add_div (u i).toNat (3^m)
    rw [show (u i).toNat % 3^m = (u j).toNat % 3^m from hc,
      show (u i).toNat / 3^m = (u j).toNat / 3^m from eq, Nat.mod_add_div] at h
    apply inj hi hj
    have := congrArg (Nat.cast : ℕ → ℤ) h
    rwa [Int.toNat_of_nonneg (small j hj).1, Int.toNat_of_nonneg (small i hi).1,
      eq_comm] at this

/-- Weight raw bits by 0.61 and 0.39. Artificial ones can only reduce the
number of false bits. A uniform residue exponent works for every prefix. -/
theorem count_codes {code : ι → List Bool} {u : ι → ℤ} {f : ℕ}
    (small : ∀ i ∈ U, 0 ≤ u i ∧ u i < 3^M) (inj : (U : Set ι).InjOn u)
    (dm : d ≤ M) (bound : 10000*f ≤ 3908*d)
    (len : ∀ i ∈ U, (code i).length = d)
    (cap : ∀ i ∈ U, (code i).count false ≤ f)
    (agree : ∀ i ∈ U, ∀ j ∈ U, code i = code j → u i ≡ u j [ZMOD (3:ℤ)^(d-f)]) :
    (U.card:ℝ) ≤ (3:ℝ)^((M:ℝ) - 0.00008*(d:ℝ)) := by
  have fd : f ≤ d := by omega
  have rm : d-f ≤ M := by omega
  have hfiber (p : List Bool) (_ : p ∈ U.image code) :
      (U.filter (fun i => code i = p)).card ≤ 2^0 * 3^(M-(d-f)) := by
    rw [pow_zero, one_mul]
    refine fiber (u := u) rm (fun i hi => small i (mem_filter.mp hi).1)
      (inj.mono (filter_subset _ U)) ?_
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact agree i hi j hj (he.trans hj'.symm)
  have est := WideEarlyCount.by_code (r := d-f)
    (by norm_num : (1:ℝ)/2 ≤ 0.61) (by norm_num)
    (fun i hi => (len i hi).trans (Nat.sub_add_cancel fd).symm)
    cap hfiber
  refine est.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have bd : (10000:ℝ)*f ≤ 3908*d := by exact_mod_cast bound
  have h₁ := mul_le_mul_of_nonneg_left CrossShort.costs.1
    (Nat.cast_nonneg (α := ℝ) (d-f))
  have h₂ := mul_le_mul_of_nonneg_left CrossShort.costs.2
    (Nat.cast_nonneg (α := ℝ) f)
  rw [Nat.cast_sub rm, Nat.cast_sub fd, Nat.cast_zero, mul_zero]
  rw [Nat.cast_sub fd] at h₁
  linarith only [bd,h₁,h₂,Nat.cast_nonneg (α := ℝ) d]

theorem count_int {u : ι → ℤ}
    (records : ∀ i ∈ U, Record H N a M r R (u i) (WidePrefix.bits (digits i)) (word i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (small : ∀ i ∈ U, 0 < u i ∧ u i < 3^M)
    (inj : (U : Set ι).InjOn u) (dn : d ≤ N) (dm : d ≤ M)
    (few : ∀ i ∈ U, 10000*(d-((word i).take (d-a)).count true) ≤ 3908*d) :
    (U.card:ℝ) ≤ (3:ℝ)^((M:ℝ) - 0.00008*(d:ℝ)) := by
  let f := 3908*d / 10000
  let code (i : ι) := (digits i ++ word i).take d
  have hf (i : ι) (hi : i ∈ U) : d - ((word i).take (d-a)).count true ≤ f := by
    have := few i hi
    unfold f
    omega
  have len (i : ι) (hi : i ∈ U) : (code i).length = d := by
    unfold code
    rw [List.length_take, List.length_append, width i hi, (records i hi).1, min_eq_left dn]
  apply count_codes (u := u) (fun i hi => ⟨(small i hi).1.le, (small i hi).2⟩) inj dm
    (show 10000*f ≤ 3908*d from Nat.mul_div_le _ _) len
  · intro i hi
    have hle : cnt a (code i) ≤ (code i).count true := by
      have h := congrArg (List.count true) (List.take_append_drop a (code i))
      rw [List.count_append] at h
      unfold cnt
      omega
    have he : cnt a (code i) = ((word i).take (d-a)).count true := prefix_count (width i hi)
    have hc := List.count_true_add_count_false (code i)
    have := hf i hi
    rw [len i hi] at hc
    omega
  · intro i hi j hj he
    have h := prefix_mod (records i hi) (records j hj) (width i hi) (width j hj)
      (d := d) he
    have := hf i hi
    exact Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (by omega :
      d-f ≤ ((word i).take (d-a)).count true)).trans (Int.modEq_iff_dvd.mp h))

theorem count_int_real {u : ι → ℤ}
    (records : ∀ i ∈ U, Record H N a M r R (u i) (WidePrefix.bits (digits i)) (word i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (small : ∀ i ∈ U, 0 < u i ∧ u i < 3^M)
    (inj : (U : Set ι).InjOn u) (dn : d ≤ N) (dm : d ≤ M)
    (few : ∀ i ∈ U, ((d-((word i).take (d-a)).count true : ℕ):ℝ) ≤ 0.3908*(d:ℝ)) :
    (U.card:ℝ) ≤ (3:ℝ)^((M:ℝ) - 0.00008*(d:ℝ)) := by
  refine count_int records width small inj dn dm (fun i hi => ?_)
  have h : (10000:ℝ)*((d-((word i).take (d-a)).count true : ℕ):ℝ) ≤
      3908*(d:ℝ) := by linarith only [few i hi]
  exact_mod_cast h

theorem count {u : ι → ℕ}
    (records : ∀ i ∈ U,
      Record H N a M r R (u i : ℤ) (WidePrefix.bits (digits i)) (word i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (small : ∀ i ∈ U, 0 < u i ∧ u i < 3^M)
    (inj : (U : Set ι).InjOn u) (dn : d ≤ N) (dm : d ≤ M)
    (few : ∀ i ∈ U, 10000*(d-((word i).take (d-a)).count true) ≤ 3908*d) :
    (U.card:ℝ) ≤ (3:ℝ)^((M:ℝ) - 0.00008*(d:ℝ)) := by
  apply count_int (u := fun i => (u i : ℤ)) records width _ _ dn dm few
  · intro i hi
    exact_mod_cast small i hi
  · intro i hi j hj he
    exact inj hi hj (Int.ofNat_inj.mp he)

end CollatzConjecture.CutPrefix

/-! # The count on a subset after splitting by a prefix

The middle is read as raw bits. Its number of zeroes can only be smaller
than the number of positions other than ordinary odd steps. A lower bound
on removed non-odd positions thus gives a valid product-weight estimate.
-/

namespace CollatzConjecture.CutMiddle

open WidePrefix FitsBinaryFamily FitsShortEncoding Finset
open CrossLog (alpha beta c)

variable {H N a M r x J m l b : ℕ} {R A B : ℤ}

private theorem mid_length {v : List Bool} (len : v.length = N) (fits : J ≤ N) :
    (middle x J v).length = J-(x-1) := by
  rw [middle,List.length_take,List.length_drop,len,min_eq_left (Nat.sub_le_sub_right fits _)]

private theorem false_eq {v : List Bool} (len : v.length = N) (fits : J ≤ N) :
    (middle x J v).count false = J-(x-1)-(middle x J v).count true := by
  have h := List.count_true_add_count_false (middle x J v)
  rw [mid_length len fits] at h
  omega

/-- The first l bits and the stored middle are disjoint. The first l bits
may end inside the digits, which all contribute to the removed budget. -/
theorem removed {d w : List Bool} {u : ℤ}
    (record : Record H N a M r R u (bits d) w) (width : d.length = a)
    (scale : (2:ℤ)^N ≤ 3^r) (xJ : x ≤ J) (fits : J ≤ N) (right : l ≤ x-1)
    (eq : b = J-(x-1)-(middle x J (d ++ w)).count true) :
    (b:ℝ) + ((l-(w.take (l-a)).count true:ℕ):ℝ) ≤ beta * r := by
  obtain ⟨len,ct,_⟩ := record
  have full : (d ++ w).length = N := by rw [List.length_append,width,len]
  have rn : r ≤ N := by
    have : w.count true ≤ w.length := List.count_le_length
    omega
  have odd : (w.drop (l-a)).count true ≤ ((d ++ w).drop l).count true := by
    rw [List.drop_append, List.count_append, width]
    exact Nat.le_add_left _ _
  have head := congrArg (List.count true) (List.take_append_drop (l-a) w)
  rw [List.count_append,ct] at head
  have head_le : (w.take (l-a)).count true ≤ l :=
    List.count_le_length.trans ((List.length_take_le _ _).trans (Nat.sub_le _ _))
  have left := congrArg (List.count false) (List.take_append_drop (x-1-l) ((d ++ w).drop l))
  rw [List.count_append,List.drop_drop,Nat.add_sub_of_le right] at left
  have mid := congrArg (List.count false) (List.take_append_drop (J-(x-1)) ((d ++ w).drop (x-1)))
  rw [List.count_append] at mid
  have total := List.count_true_add_count_false ((d ++ w).drop l)
  rw [List.length_drop,full] at total
  rw [← false_eq full fits] at eq
  unfold middle at eq
  have bound : b+(l-(w.take (l-a)).count true) ≤ N-r := by omega
  have all : ((N-r:ℕ):ℝ) ≤ beta*r := by
    simpa only [mul_one,beta,CrossLog.lam] using
      CrossScale.doubles (M := r) (C := 1) scale rn (by simp)
  exact (show (b:ℝ)+((l-(w.take (l-a)).count true:ℕ):ℝ) ≤ ((N-r:ℕ):ℝ) by
    exact_mod_cast bound).trans all

theorem basic {d w : List Bool} {u : ℤ}
    (record : Record H N a M r R u (bits d) w) (width : d.length = a)
    (scale : (2:ℤ)^N ≤ 3^r) (xJ : x ≤ J) (fits : J ≤ N)
    (eq : b = J-(x-1)-(middle x J (d ++ w)).count true) :
    (b:ℝ) ≤ beta * r := by
  simpa using removed record width scale xJ fits (Nat.zero_le (x-1)) eq

theorem saved {d w : List Bool} {u : ℤ} {τ : ℝ}
    (record : Record H N a M r R u (bits d) w) (width : d.length = a)
    (scale : (2:ℤ)^N ≤ 3^r) (xJ : x ≤ J) (fits : J ≤ N)
    (lower : τ * (M:ℝ)-2 ≤ l) (right : l ≤ x-1)
    (many : 0.3908 * (l:ℝ) ≤ ((l-(w.take (l-a)).count true:ℕ):ℝ))
    (eq : b = J-(x-1)-(middle x J (d ++ w)).count true) :
    (b:ℝ) ≤ beta * r - 0.3908*(τ*(M:ℝ)-2) := by
  linarith only [removed record width scale xJ fits right eq, lower, many]

private theorem convert_base (t : ℝ) : (2:ℝ)^t = 3^(alpha*t) := by
  have h : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<3)).ne'
  rw [Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos (by norm_num)]
  unfold alpha
  congr 1
  field_simp

private theorem factor : (3:ℝ)^(0.811:ℝ) ≤ 5/2 := by
  refine le_of_pow_le_pow_left₀ (n := 6) (by decide) (by norm_num) ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
  calc
    _ ≤ (3:ℝ)^((5:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ _ := by rw [Real.rpow_natCast]; norm_num

private theorem combine {s t : ℝ}
    (rate : s + t + alpha*0.0000000002*M ≤ 0.9999999975*M + 0.811) :
    (3:ℝ)^s * 3^t * (25*(M:ℝ)*2^(0.0000000002*(M:ℝ))) ≤
      (25*(M:ℝ)*(5/2))*3^(0.9999999975*(M:ℝ)) := by
  have pos : (0:ℝ) < 3 := by norm_num
  calc
    _ = 25*(M:ℝ) * (3:ℝ)^(s+t+alpha*0.0000000002*M) := by
      rw [convert_base, Real.rpow_add pos, Real.rpow_add pos, mul_assoc alpha]
      ring
    _ ≤ 25*(M:ℝ) * (3:ℝ)^(0.9999999975*(M:ℝ)+0.811) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) rate)
        (by positivity)
    _ ≤ _ := by
      rw [Real.rpow_add pos, mul_comm ((3:ℝ)^(0.9999999975*(M:ℝ))), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor (by positivity))
        (by positivity)

variable {ι : Type*} {U : Finset ι} {digits w : ι → List Bool} {u : ι → ℤ}

/-- The slope can be chosen before restricting to U. Choose a member
maximizing the raw zero count so that the rate is applied to an actual
record, with no factor for the number of possible zero counts. -/
theorem count {P : ℝ} (big : 10^9 ≤ M) (pos : 0 ≤ R)
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)))
    (xJ : x ≤ J) (fits : J ≤ N) (le : m ≤ N-J)
    (high : 2^x*(3:ℤ)^M < 2^(J+m+1)) (scale : (2:ℤ)^N ≤ 3^r)
    (oddB : ¬ (2:ℤ) ∣ B) (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A)
    (records : ∀ i ∈ U, Record H N a M r R (u i) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ι).InjOn (fun i => (digits i ++ w i).drop (x-1)))
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^(beta + 0.0000000002*(M:ℝ)) * 2^(a+j))
    (lo : 1/2 ≤ P) (hi : P < 1)
    (rate : ∀ i ∈ U, ∀ b : ℕ,
      b = J-(x-1)-(middle x J (digits i ++ w i)).count true →
      c P * ((J-(x-1):ℕ):ℝ) + (c (1-P)-c P) * b +
        0.5994 * (m:ℝ) + 0.3057 * (beta + 0.0000000002*M) +
        alpha*0.0000000002*M ≤ 0.9999999975*(M:ℝ) + 0.811) :
    (U.card:ℝ) ≤ (25*(M:ℝ)*(5/2))*3^(0.9999999975*(M:ℝ)) := by
  rcases U.eq_empty_or_nonempty with empty | hU
  · rw [empty, card_empty, Nat.cast_zero]
    positivity
  let mid (i : ι) := middle x J (digits i ++ w i)
  have full (i : ι) (h : i ∈ U) : (digits i ++ w i).length = N := by
    rw [List.length_append,width i h,(records i h).1]
  obtain ⟨i,hmem,hmax⟩ := exists_max_image U (fun j => (mid j).count false) hU
  have mid_cost := FitsBinaryMiddleCost.by_false (F := U.image mid) (n := J-(x-1))
    (b := (mid i).count false) lo hi (by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact mid_length (full j hj) fits) (by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact hmax j hj)
  rw [CrossLog.middle (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) lo) hi] at mid_cost
  have cost := rate i hmem ((mid i).count false) (false_eq (full i hmem) fits)
  have hb : 0 ≤ beta := by
    change 0 ≤ CrossNumerics.lam - 1
    linarith only [CrossNumerics.lam_bounds.1]
  have tail := CutLabel.tail_cost (by positivity : 0 ≤ beta + 0.0000000002*(M:ℝ))
    (show m ≤ N by omega) scale records width cap
  have label : 1 + 8*(R.toNat:ℝ) ≤ 25*(M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)) := by
    have large : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have q : 1 ≤ (M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)) :=
      one_le_mul_of_one_le_of_one_le large (Real.one_le_rpow (by norm_num) (by positivity))
    have cast : (R.toNat:ℝ) = (R:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pos
    rw [cast]
    linarith only [size,q]
  have initial := Nat.cast_le (α := ℝ) |>.mpr
    (CutLabel.count pos xJ fits le high.le scale oddB ca cb slope records width delete)
  push_cast at initial
  refine initial.trans ((mul_le_mul (mul_le_mul mid_cost tail (by positivity) (by positivity))
    label (by positivity) (by positivity)).trans ?_)
  apply combine
  linarith only [cost]

end CollatzConjecture.CutMiddle

/-!
# Separation in four ranges after the first failed deletion

The scalar data come from the same slope as the short label. The upper
dyadic estimate forces J to be large when the stored suffix is short.
This permits a second application of the four-interval result with
M increased by the integer part of 0.0047 M.
-/

namespace CollatzConjecture.CutSeparate

open Real

variable {H M r x J m : ℕ} {R A B : ℤ}

/-- A coarse dyadic lower bound suffices for the larger parameter. -/
theorem long_position (high : 2^x*(3:ℤ)^M < 2^(J+m+1)) : x + M ≤ J + m := by
  have le : (2:ℤ)^(x+M) ≤ 2^x*3^M := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (2:ℤ) ≤ 3) _) (by positivity)
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℤ) < 2)).mp
    (le.trans_lt high))

theorem upper_position (low : (2:ℤ)^(J+m) ≤ 2^x*3^M) :
    (J:ℝ) ≤ x + 1.585*(M:ℝ) := by
  have h : (2:ℝ)^(J+m) ≤ 2^x*3^M := by exact_mod_cast low
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    Nat.cast_add] at hl
  have h₃ : log 3 ≤ 1.585 * log 2 := by
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  apply le_of_mul_le_mul_right _ h₂
  linarith only [hl, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) M),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h₂.le]

/-- The same numerator and denominator work at every parameter between
M and the threshold set by H+J. -/
theorem at_scale {Y : ℕ} (height : H = 4*M+82) (large : 10^9 ≤ M)
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)))
    (low : (2:ℤ)^(J+m) ≤ 2^x*3^M) (high : 2^x*(3:ℤ)^M < 2^(J+m+1))
    (oddA : ¬ (2:ℤ) ∣ A) (oddB : ¬ (2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A) (tiny : (m:ℝ) < 0.00001*M)
    (grow : M ≤ Y) (room : 4*Y < H+J) :
    (1.354*(Y:ℝ) < r → 0.067*(Y:ℝ) ≤ x) ∧
    (1.396*(Y:ℝ) < r → 0.072*(Y:ℝ) ≤ x) := by
  have inc : (M:ℝ) ≤ Y := by exact_mod_cast grow
  have up : ((H+J:ℕ):ℝ) ≤ 4*(Y:ℝ)+82+x+1.585*Y := by
    rw [height]
    push_cast
    linarith only [upper_position low, inc]
  have ha : |(A:ℝ)| ≤ 3*(Y:ℝ)*2^((x:ℝ)+0.000000112*Y) := by
    have ar : |(A:ℝ)| ≤ (R:ℝ)*2^x := by exact_mod_cast ca
    refine ar.trans ((mul_le_mul_of_nonneg_right size (by positivity)).trans ?_)
    rw [mul_assoc, mul_comm ((2:ℝ)^(0.0000000002*(M:ℝ))), ← rpow_natCast (2:ℝ) x,
      ← rpow_add (by norm_num : (0:ℝ) < 2)]
    refine mul_le_mul (by linarith only [inc]) ?_ (by positivity) (by positivity)
    exact rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [inc, Nat.cast_nonneg (α := ℝ) M])
  have hb : |B| ≤ (2:ℤ)^(m+1) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < 2^J)
    rw [mul_comm ((2:ℤ)^(m+1)), ← pow_add, ← Nat.add_assoc]
    exact cb.trans high.le
  have an : A ≠ 0 := fun eq => oddA (eq.symm ▸ dvd_zero _)
  have bn : B ≠ 0 := fun eq => oddB (eq.symm ▸ dvd_zero _)
  have small : (m:ℝ) < 0.00001*Y := by linarith only [tiny, inc]
  exact FourSeparation.input (large.trans grow) room up small an bn ha hb slope

/-- Retain the exact upper dyadic inequality when selecting the scale.
In the last implication the extra 0.0047 M is rounded down. -/
theorem alternatives (height : H = 4*M+82) (large : 10^9 ≤ M)
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)))
    (low : (2:ℤ)^(J+m) ≤ 2^x*3^M) (high : 2^x*(3:ℤ)^M < 2^(J+m+1))
    (oddA : ¬ (2:ℤ) ∣ A) (oddB : ¬ (2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A) (tiny : (m:ℝ) < 0.00001*M) :
    (1.354*(M:ℝ) < r → 0.067*(M:ℝ) ≤ x) ∧
    (1.396*(M:ℝ) < r → 0.072*(M:ℝ) ≤ x) ∧
    (1.4026*(M:ℝ) < r → 0.0723383*(M:ℝ) ≤ x) := by
  have orig := at_scale height large size low high oddA oddB ca cb slope tiny
    le_rfl (by omega)
  refine ⟨orig.1, orig.2, ?_⟩
  intro hr
  let Y := M + 47*M / 10000
  have half : 2*m ≤ M := by
    exact_mod_cast (show 2*(m:ℝ) ≤ M by
      linarith only [tiny, Nat.cast_nonneg (α := ℝ) M])
  have room : 4*Y < H+J := by
    have := long_position high
    unfold Y
    omega
  have bigger := at_scale (Y := Y) height large size low high oddA oddB ca cb slope tiny
    (Nat.le_add_right _ _) room
  have hi : 10000*(Y:ℝ) ≤ 10047*M := by
    exact_mod_cast (show 10000*Y ≤ 10047*M by unfold Y; omega)
  have lo : 10047*(M:ℝ) < 10000*((Y:ℝ)+1) := by
    exact_mod_cast (show 10047*M < 10000*(Y+1) by unfold Y; omega)
  have hM : (10:ℝ)^9 ≤ M := by exact_mod_cast large
  have h := bigger.2 (by linarith only [hi, hr, hM])
  linarith only [h, lo, hM]

theorem cases_bound (height : H = 4*M+82) (large : 10^9 ≤ M)
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)))
    (low : (2:ℤ)^(J+m) ≤ 2^x*3^M) (high : 2^x*(3:ℤ)^M < 2^(J+m+1))
    (oddA : ¬ (2:ℤ) ∣ A) (oddB : ¬ (2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (slope : (3:ℤ)^r ∣ 2^(H+J)*B-A) (tiny : (m:ℝ) < 0.00001*M)
    (cap : (r:ℝ) ≤ 1.403*M) :
    (r:ℝ) ≤ 1.354*M ∨
    ((r:ℝ) ≤ 1.396*M ∧ 0.067*(M:ℝ) ≤ x) ∨
    ((r:ℝ) ≤ 1.4026*M ∧ 0.072*(M:ℝ) ≤ x) ∨
    ((r:ℝ) ≤ 1.403*M ∧ 0.0723383*(M:ℝ) ≤ x) := by
  obtain ⟨first,second,third⟩ :=
    alternatives height large size low high oddA oddB ca cb slope tiny
  rcases le_or_gt (r:ℝ) (1.354*M) with h₁|h₁
  · exact .inl h₁
  rcases le_or_gt (r:ℝ) (1.396*M) with h₂|h₂
  · exact .inr (.inl ⟨h₂, first h₁⟩)
  rcases le_or_gt (r:ℝ) (1.4026*M) with h₃|h₃
  · exact .inr (.inr (.inl ⟨h₃, second h₂⟩))
  exact .inr (.inr (.inr ⟨cap, third h₃⟩))

end CollatzConjecture.CutSeparate

/-!
# Rates for the initial deletion argument

At the short suffix the saving in the exponent is of order 10⁻⁹.
To control the cancellation, estimate the cost decrease from a fair
bit and the difference between the two prices directly.
-/

namespace CollatzConjecture.CutRate
open Real CrossLog

theorem prices :
    c 0.50003 ≤ alpha - 0.0000546127149 ∧
    c (1-0.50003) - c 0.50003 ≤ 0.0001092287077 := by
  have plus := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := -0.00006) (by norm_num) 2)
  have minus := abs_le.mp (abs_log_sub_add_sum_range_le
    (x := 0.00006) (by norm_num) 2)
  rw [show (1 - -0.00006 : ℝ) = 0.50003 * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at plus
  rw [show (1 - 0.00006 : ℝ) = (1-0.50003) * 2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at minus
  norm_num [Finset.sum_range_succ] at plus minus
  have h3 : 0 < log 3 := log_pos (by norm_num)
  unfold c alpha
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', ← sub_div, le_div_iff₀ h3]
    linarith only [plus.1, log_three_lt_d9]
  · rw [← sub_div, div_le_iff₀ h3]
    linarith only [plus.2, minus.1, log_three_gt_d9]

private theorem lam_lo : 1.58496249 ≤ lam := by
  rw [lam, le_div_iff₀ (log_pos (by norm_num))]
  linarith only [log_three_gt_d9, log_two_lt_d9]

private theorem lam_hi : lam ≤ 1.584962502 := by
  rw [lam, div_le_iff₀ (log_pos (by norm_num))]
  linarith only [log_three_lt_d9, log_two_gt_d9]

private theorem beta_hi : beta ≤ 0.584962502 := by
  unfold beta
  linarith only [lam_hi]

private theorem alpha_bounds : 0.6309 ≤ alpha ∧ alpha ≤ 0.631 := by
  rw [alpha, le_div_iff₀ (log_pos (by norm_num)), div_le_iff₀ (log_pos (by norm_num))]
  constructor <;> linarith only [log_two_lt_d9, log_two_gt_d9, log_three_gt_d9, log_three_lt_d9]

variable {n m b M x r : ℕ}

/-- A terminal string of at least one part in 100000 pays for the uniform choice. -/
theorem uniform (len : (n:ℝ) + m ≤ lam*M + 1) (large : 0.00001*(M:ℝ) ≤ m) :
    c (1/2) * n + (c (1-1/2) - c (1/2)) * b +
      0.5994 * (m:ℝ) + 0.3057 * (beta + 0.0000000002*M) + alpha*0.0000000002*M ≤
        0.9999999975*(M:ℝ) + 0.811 := by
  have half : c (1/2) = alpha := by simp [c,alpha]
  rw [show (1-1/2:ℝ) = 1/2 by norm_num, sub_self, zero_mul, add_zero, half]
  have inv : alpha * lam = 1 := by
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have h3 : 0 < log 3 := log_pos (by norm_num)
    unfold alpha lam
    field_simp
  have scale := mul_le_mul_of_nonneg_left len
    (show 0 ≤ alpha by linarith only [alpha_bounds.1])
  rw [mul_add alpha (lam*M), ← mul_assoc, inv, one_mul, mul_one] at scale
  have hM := Nat.cast_nonneg (α := ℝ) M
  linarith only [scale, large, alpha_bounds.2, beta_hi, hM,
    mul_le_mul_of_nonneg_right alpha_bounds.1 (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right alpha_bounds.2 hM]

theorem biased (len : (n:ℝ) + m ≤ lam*M + 1)
    (bound : (b:ℝ) ≤ 0.7924326*M + 0.7816) :
    c 0.50003 * n + (c (1-0.50003) - c 0.50003) * b +
      0.5994 * (m:ℝ) + 0.3057 * (beta + 0.0000000002*M) + alpha*0.0000000002*M ≤
        0.9999999975*(M:ℝ) + 0.811 := by
  have inv : alpha * lam = 1 := by
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have h3 : 0 < log 3 := log_pos (by norm_num)
    unfold alpha lam
    field_simp
  have hM := Nat.cast_nonneg (α := ℝ) M
  have hm := Nat.cast_nonneg (α := ℝ) m
  have scale := mul_le_mul_of_nonneg_left len
    (show 0 ≤ alpha - 0.0000546127149 by linarith only [alpha_bounds.1])
  rw [mul_add _ (lam*M), ← mul_assoc, sub_mul alpha _ lam, inv] at scale
  have lower := mul_le_mul_of_nonneg_right lam_lo hM
  have left := mul_le_mul_of_nonneg_right prices.1 (Nat.cast_nonneg (α := ℝ) n)
  have right := mul_le_mul_of_nonneg_right prices.2 (Nat.cast_nonneg (α := ℝ) b)
  have slack := mul_le_mul_of_nonneg_right alpha_bounds.2 hM
  have tail := mul_le_mul_of_nonneg_right alpha_bounds.1 hm
  linarith only [scale, lower, left, right, slack, tail, hm, hM, beta_hi, alpha_bounds.2, bound]

end CollatzConjecture.CutRate

/-!
# Weighted prefix codes for the early branch

For fixed initial displacement length, the first prefix satisfying the
double-letter budget is a prefix code. Taking that first prefix requires no
extra condition on the stopping lemma.
-/

namespace CollatzConjecture.CutEarly

open Real Finset CrossLog RiseShadow

noncomputable def wt (w : List Bool) : ℝ :=
  (0.631 : ℝ) ^ w.count true * (0.369 : ℝ) ^ w.count false

theorem wt_nonneg (w : List Bool) : 0 ≤ wt w := by
  unfold wt
  positivity

private theorem children (p : List Bool) : wt (p ++ [false]) + wt (p ++ [true]) = wt p := by
  simp [wt, pow_succ]
  ring

private theorem kraft_aux (n : ℕ) (F : Finset (List Bool)) (p : List Bool)
    (starts : ∀ w ∈ F, p <+: w)
    (len : ∀ w ∈ F, w.length ≤ p.length + n)
    (free : ∀ v ∈ F, ∀ w ∈ F, v <+: w → v = w) :
    ∑ w ∈ F, wt w ≤ wt p := by
  induction n generalizing p F with
  | zero =>
    have sub : F ⊆ {p} := fun w hw =>
      mem_singleton.mpr ((starts w hw).eq_of_length_le (by simpa using len w hw)).symm
    exact (sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => wt_nonneg w)).trans_eq
      (sum_singleton wt p)
  | succ n ih =>
    by_cases hp : p ∈ F
    · have sub : F ⊆ {p} := fun w hw =>
        mem_singleton.mpr (free p hp w hw (starts w hw)).symm
      exact (sum_le_sum_of_subset_of_nonneg sub (fun w _ _ => wt_nonneg w)).trans_eq
        (sum_singleton wt p)
    let child (b : Bool) := F.filter fun w => (p ++ [b]) <+: w
    have cover : F ⊆ child false ∪ child true := by
      intro w hw
      obtain ⟨s,rfl⟩ := starts w hw
      cases s with
      | nil => exact (hp (by simpa using hw)).elim
      | cons b s =>
        have here : p ++ b :: s ∈ child b := mem_filter.mpr
          ⟨hw, ⟨s, by simp⟩⟩
        cases b
        · exact mem_union_left _ here
        · exact mem_union_right _ here
    have bound (b : Bool) : ∑ w ∈ child b, wt w ≤ wt (p ++ [b]) := by
      refine ih _ _ (fun _ hw => (mem_filter.mp hw).2) ?_ ?_
      · intro w hw
        have h := len w (mem_filter.mp hw).1
        simp only [List.length_append, List.length_singleton]
        omega
      · exact fun v hv w hw => free v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
    have hu := sum_union_inter (s₁ := child false) (s₂ := child true) (f := wt)
    have hn : 0 ≤ ∑ w ∈ child false ∩ child true, wt w := sum_nonneg fun w _ => wt_nonneg w
    refine (sum_le_sum_of_subset_of_nonneg cover (fun w _ _ => wt_nonneg w)).trans ?_
    linarith only [hu, hn, bound false, bound true, children p]

theorem kraft (F : Finset (List Bool))
    (free : ∀ v ∈ F, ∀ w ∈ F, v <+: w → v = w) :
    ∑ w ∈ F, wt w ≤ 1 := by
  have h := kraft_aux (F.sup List.length) F [] (fun _ _ => List.nil_prefix)
    (fun _ hw => by simpa using (le_sup (f := List.length) hw)) free
  simpa [wt] using h

def Hit (M a : ℕ) (w : List Bool) : Prop :=
  ((a+w.count false:ℕ):ℝ) ≤ beta*w.count true - 0.0000000002*M

def First (M a : ℕ) (w : List Bool) : Prop :=
  Hit M a w ∧ ∀ j < w.length, ¬Hit M a (w.take j)

variable {M a x y : ℕ} {v w : List Bool}

theorem first_unique (hv : First M a v) (hw : First M a w) (hp : v <+: w) : v = w := by
  apply hp.eq_of_length_le
  by_contra! lt
  apply hw.2 v.length lt
  obtain ⟨s,rfl⟩ := hp
  rw [List.take_left]
  exact hv.1

private theorem take_run (h : Run x w y) (i : ℕ) : ∃ z, Run x (w.take i) z := by
  induction h with
  | nil => exact ⟨_, by simp only [List.take_nil]; exact .nil⟩
  | @double w y h ih =>
    by_cases le : i ≤ w.length
    · rwa [List.take_append_of_le_length le]
    rw [List.take_of_length_le (by simp; omega)]
    exact ⟨_, .double h⟩
  | @inverseOdd w y z h edge ih =>
    by_cases le : i ≤ w.length
    · rwa [List.take_append_of_le_length le]
    rw [List.take_of_length_le (by simp; omega)]
    exact ⟨_, .inverseOdd h edge⟩

/-- An arbitrary qualifying run can be shortened to its first qualifying
prefix at the same displacement. -/
theorem shorten (run : Run x w y) (low : w.count true ≤ M) (hit : Hit M a w) :
    ∃ v z, Run x v z ∧ v.count true ≤ M ∧ First M a v := by
  classical
  have he : ∃ i, i ≤ w.length ∧ Hit M a (w.take i) :=
    ⟨w.length, le_rfl, by rwa [List.take_length]⟩
  let j := Nat.find he
  obtain ⟨le,hj⟩ := Nat.find_spec he
  obtain ⟨z,hz⟩ := take_run run j
  refine ⟨w.take j,z,hz,?_,hj,?_⟩
  · have h := congrArg (List.count true) (List.take_append_drop j w)
    rw [List.count_append] at h
    omega
  · intro i hi
    rw [List.length_take_of_le le] at hi
    rw [List.take_take, min_eq_left hi.le]
    exact fun h => Nat.find_min he hi ⟨hi.le.trans le,h⟩

private theorem prices :
    0 ≤ log 3 + log 0.631 + beta * log 0.369 ∧ log 0.369 ≤ -0.9 * log 3 := by
  have odd := log_le_log (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ) ≤ 0.631^19 * 3^8)
  have lo := log_le_log (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ) ≤ 0.369^11 * 3^10)
  have high := log_le_log (by positivity : (0:ℝ)<0.369^10 * 3^9)
    (by norm_num : (0.369:ℝ)^10 * 3^9 ≤ 1)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_one] at odd lo high
  have hb : beta ≤ 0.584963 := by
    have h : lam ≤ 1.584963 := CrossNumerics.lam_bounds.2
    unfold beta
    linarith only [h]
  have hn : log 0.369 ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at odd lo high hn ⊢
  constructor
  · linarith only [odd,lo, mul_le_mul_of_nonpos_right hb hn,
      log_pos (by norm_num : (1:ℝ)<3)]
  · linarith only [high]

theorem charge (low : w.count true ≤ M) (hit : Hit M a w) :
    (3:ℝ)^(M-w.count true) ≤
      (3:ℝ)^(0.99999999982*(M:ℝ)) * (0.369:ℝ)^a * wt w := by
  unfold Hit at hit
  rw [Nat.cast_add] at hit
  unfold wt
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, Nat.cast_sub low, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by norm_num), log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  have hn : log 0.369 ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  linarith only [mul_le_mul_of_nonpos_right hit hn,
    mul_nonneg prices.1 (Nat.cast_nonneg (α := ℝ) (w.count true)),
    mul_le_mul_of_nonneg_right prices.2 (Nat.cast_nonneg (α := ℝ) M)]

end CollatzConjecture.CutEarly

/-!
# All early lifts at threshold 0.0000000002

At fixed a there are at most 2^a displacements. Charge each possible
residual word at its first qualifying prefix, and sum over a using the
geometric ratio 2·0.369. The cost of all early lifts has constant 4.
-/

namespace CollatzConjecture.CutEarly

open WideData RiseShadow Finset

variable {M a u : ℕ} {U : Finset ℕ}

private theorem witness (h : ∃ r b, Early 0.0000000002 M r b a u) :
    ∃ w : List Bool, ∃ d x y : ℕ, First M a w ∧ w.count true ≤ M ∧
      d < 2^a ∧ x+1+d = 2^(4*M+82+a)*u ∧ Run x w y ∧ u < 3^M := by
  obtain ⟨r,b,lt,lo,ab,bd,w,d,x,y,ct,cf,hd,eq,run⟩ := h
  have hh : Hit M a w := by
    rw [Hit,ct,cf,Nat.add_sub_of_le ab]
    exact bd
  obtain ⟨v,z,hv,low,first⟩ := shorten run (ct.trans_le lo) hh
  exact ⟨v,d,x,z,first,low,hd,eq,hv,lt⟩

/-- All displacement choices and all odd counts are allowed at fixed a. -/
theorem fixed (all : ∀ u ∈ U, ∃ r b, Early 0.0000000002 M r b a u) :
    (U.card:ℝ) ≤ (3:ℝ)^(0.99999999982*(M:ℝ)) * (0.738:ℝ)^a := by
  classical
  choose! w d x y hw using fun u hu => witness (all u hu)
  have first (t : List Bool) (ht : t ∈ U.image w) : First M a t ∧ t.count true ≤ M := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact ⟨(hw u hu).1,(hw u hu).2.1⟩
  have mass : ∑ t ∈ U.image w, wt t ≤ 1 :=
    kraft _ (fun v hv t ht => first_unique (first v hv).1 (first t ht).1)
  have fiber (t : List Bool) (ht : t ∈ U.image w) :
      (U.filter fun u => w u = t).card ≤ 2^a * 3^(M-t.count true) := by
    let r := t.count true
    have hr : r ≤ M := (first t ht).2
    have size : (U.filter fun u => w u = t).card ≤
        (range (2^a) ×ˢ range (3^(M-r))).card := by
      apply card_le_card_of_injOn (fun u => (d u, u / 3^r))
      · intro u hu
        have h := (mem_filter.mp hu).1
        obtain ⟨_,_,hd,_,_,lt⟩ := hw u h
        refine mem_product.mpr ⟨mem_range.mpr hd, mem_range.mpr ?_⟩
        change u / 3^r < 3^(M-r)
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hr]
        exact lt
      · intro u hu v hv e
        obtain ⟨hu,wu⟩ := mem_filter.mp hu
        obtain ⟨hv,wv⟩ := mem_filter.mp hv
        have de : d u = d v := congrArg Prod.fst e
        have qe : u / 3^r = v / 3^r := congrArg Prod.snd e
        obtain ⟨_,_,_,eu,ru,_⟩ := hw u hu
        obtain ⟨_,_,_,ev,rv,_⟩ := hw v hv
        rw [← de] at ev
        rw [wu] at ru
        rw [wv] at rv
        have rem : u % 3^r = v % 3^r := WideEncode.lift_mod ru rv eu ev
        have eq := Nat.mod_add_div u (3^r)
        rw [rem,qe,Nat.mod_add_div] at eq
        exact eq.symm
    simpa only [card_product,card_range] using size
  let B := (3:ℝ)^(0.99999999982*(M:ℝ)) * (0.738:ℝ)^a
  have cost (t : List Bool) (ht : t ∈ U.image w) :
      ((U.filter fun u => w u = t).card:ℝ) ≤ B * wt t := by
    have h : ((U.filter fun u => w u = t).card:ℝ) ≤
        (2:ℝ)^a * 3^(M-t.count true) := by exact_mod_cast fiber t ht
    refine h.trans ((mul_le_mul_of_nonneg_left
      (charge (first t ht).2 (first t ht).1.1) (by positivity)).trans_eq ?_)
    unfold B
    rw [show (0.738:ℝ) = 2*0.369 by norm_num, mul_pow]
    ring
  calc
    _ = ∑ t ∈ U.image w, ((U.filter fun u => w u = t).card:ℝ) := by
      exact_mod_cast card_eq_sum_card_image w U
    _ ≤ ∑ t ∈ U.image w, B * wt t := sum_le_sum cost
    _ ≤ B := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by unfold B; positivity) mass

private theorem geom (n : ℕ) : ∑ a ∈ range n, (0.738:ℝ)^a ≤ 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ', ← Finset.mul_sum, pow_zero]
    linarith

/-- Early records of any lengths, grouped only by displacement length a.
This uses the original Early predicate of HighExcess. -/
theorem count (all : ∀ u ∈ U, ∃ r b a, Early 0.0000000002 M r b a u) :
    (U.card:ℝ) ≤ 4 * (3:ℝ)^(0.99999999982*(M:ℝ)) := by
  classical
  choose! a ha using fun u hu => show ∃ a r b, Early 0.0000000002 M r b a u from by
    obtain ⟨r,b,a,h⟩ := all u hu
    exact ⟨a,r,b,h⟩
  have mass : ∑ j ∈ U.image a, (0.738:ℝ)^j ≤ 4 := by
    have sub : U.image a ⊆ range (U.sup a+1) := by
      intro j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := a) hu))
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (geom _)
  let B := (3:ℝ)^(0.99999999982*(M:ℝ))
  calc
    _ = ∑ j ∈ U.image a, ((U.filter fun u => a u = j).card:ℝ) := by
      exact_mod_cast card_eq_sum_card_image a U
    _ ≤ ∑ j ∈ U.image a, B * (0.738:ℝ)^j := by
      refine sum_le_sum fun j _ => fixed (fun u hu => ?_)
      obtain ⟨hmem,rfl⟩ := mem_filter.mp hu
      exact ha u hmem
    _ ≤ 4 * B := by
      rw [← Finset.mul_sum,mul_comm 4]
      exact mul_le_mul_of_nonneg_left mass (by unfold B; positivity)

end CollatzConjecture.CutEarly

/-!
# Stopped and padded records at cap 1.403

The general extraction uses the cap only to control twice the excess.
The early branch is charged by CutEarly.count and the late branch keeps
the padded word, without a cut at the M-th ordinary odd.
-/

namespace CollatzConjecture.CutEarly

open WideData CrossLog RiseShadow WideStop

theorem prepare_general {C ε : ℝ} {M u : ℕ} (high : C ≤ 1.5) (positive : 0 ≤ ε)
    (large : 100 ≤ M) (paid : Supported C M u) :
    ∃ (a d x y : ℕ) (w : List Bool),
      d < 2^a ∧ x+1+d=2^(4*M+82+a)*u ∧ Run x w y ∧
      (w.count true:ℝ) ≤ C*M ∧ 1 < gain a w ∧
      (w.count true ≤ M → ((a+w.count false:ℕ):ℝ) ≤ beta*w.count true-ε*M) ∧
      (∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤ 2^(beta+ε*(M:ℝ))*2^(a+j)) := by
  obtain ⟨hu,_,m,mq,q,j,y,height,_,rise,price,hit,lo,hi⟩ := paid
  obtain ⟨v,path,odds⟩ := RiseCount.reversePath j y
  rw [hit] at path
  rw [← odds] at lo hi
  have large' : 1 ≤ M := by omega
  have bound : 2*(v.count true-q) ≤ 3*M := by
    have b := hi.trans (mul_le_mul_of_nonneg_right high (Nat.cast_nonneg M))
    exact_mod_cast (show 2*((v.count true-q:ℕ):ℝ) ≤ 3*M by
      linarith only [b,Nat.cast_nonneg (α := ℝ) M])
  have fee := (ReferencePrice.excessPrice (r:=v.count true-q)
    height hu rise path (by omega) bound large').mp price
  obtain ⟨q',mq',x,b,t,_,rise',head,cnt,front,tail,tc,dc⟩ :=
    ReferenceCancel.cancel rise path (by omega)
  have reach := (transfer_cleared (m:=m) head (by rw [cnt];exact rise')).mp front
  have eq : x+1+RiseShadow.dist b = 2^(4*M+82+b.count false)*u := by
    rw [reach.2,height,add_comm (4*M+82),pow_add 2 (b.count false),mul_assoc]
  have nice : 1 < gain (b.count false) t := by
    rw [gain,lt_div_iff₀ (by positivity),one_mul]
    have pow : (2:ℕ)^(b.count false+t.length) < 3^t.count true := by
      have len : b.count false+t.length = v.count true-q+v.count false := by
        have := List.count_true_add_count_false t
        omega
      rw [len,tc]
      have positive : 0 < (2:ℕ)^(v.count true-q+v.count false) := by positivity
      omega
    exact_mod_cast pow
  obtain ⟨w,z,run,le,f,early,cap⟩ := WideStop.stop positive tail (by omega : M < t.count true) nice
  refine ⟨b.count false,_,x,z,w,reach.1.bound,eq,run,?_,f,early,cap⟩
  exact le_trans (by exact_mod_cast (le.trans_eq tc)) hi

variable {M u : ℕ}

theorem prepare (large : 100 ≤ M) (paid : Supported 1.403 M u) :
    ∃ (a d x y : ℕ) (w : List Bool),
      d < 2^a ∧ x+1+d=2^(4*M+82+a)*u ∧ Run x w y ∧
      (w.count true:ℝ) ≤ 1.403*M ∧ 1 < gain a w ∧
      (w.count true ≤ M → ((a+w.count false:ℕ):ℝ) ≤ beta*w.count true-0.0000000002*M) ∧
      (∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤
        2^(beta+0.0000000002*(M:ℝ))*2^(a+j)) :=
  prepare_general (by norm_num) (by norm_num) large paid

/-- A late record indexed only by the total odd count and the length of
its initial binary displacement. -/
def Padded (M r a u : ℕ) : Prop :=
  0 < u ∧ u < 3^M ∧ M < r ∧ (r:ℝ) ≤ 1.403*M ∧ a+r ≤ WidePad.size r ∧
    ∃ digits w : List Bool, digits.length = a ∧ a + w.length = WidePad.size r ∧
      w.count true = r ∧
      (3:ℤ)^r ∣ 2^(4*M+82+WidePad.size r)*(u:ℤ) -
        FitsBinarySuffix.P w (WidePrefix.bits digits) ∧
      (∀ j ≤ w.length, (3:ℝ)^((w.take j).count true) ≤
        2^(beta+0.0000000002*(M:ℝ))*2^(a+j))

theorem classify (large : 100 ≤ M) (paid : Supported 1.403 M u) :
    (∃ r b a, Early 0.0000000002 M r b a u) ∨ (∃ r a, Padded M r a u) := by
  obtain ⟨a,d,x,y,w,hd,eq,path,upper,high,early,cap⟩ := prepare large paid
  rcases le_or_gt (w.count true) M with low|more
  · exact Or.inl ⟨w.count true,a+w.count false,a,paid.2.1,low,by omega,early low,
      w,d,x,y,rfl,by omega,hd,eq,path⟩
  rw [gain,lt_div_iff₀ (by positivity),one_mul] at high
  obtain ⟨v,z,run,odds,size,limits⟩ := WidePad.pad path rfl high cap
  obtain ⟨D,len,_,legal⟩ := WideEncode.encode run eq hd
  have h : v.count true ≤ v.length := List.count_le_length
  refine Or.inr ⟨w.count true,a,paid.1,paid.2.1,more,upper,by omega,D,v,
    len,size,odds,?_,limits⟩
  rw [← CrossTrim.full, List.length_append, len, Nat.add_sub_cancel_left, ← size, ← odds]
  exact legal

/-- A plug-in bound for any subsequent analysis of the late records. -/
theorem combine {B : ℝ} {U : Finset ℕ} (large : 100 ≤ M)
    (all : ∀ u ∈ U, Supported 1.403 M u)
    (late : ∀ V : Finset ℕ, (∀ u ∈ V, ∃ r a, Padded M r a u) → (V.card:ℝ) ≤ B) :
    (U.card:ℝ) ≤ 4 * (3:ℝ)^(0.99999999982*(M:ℝ)) + B := by
  classical
  let E (u : ℕ) := ∃ r b a, Early 0.0000000002 M r b a u
  have left := count (U := U.filter E) (fun _ hu => (Finset.mem_filter.mp hu).2)
  have right := late (U.filter fun u => ¬E u) (by
    intro u hu
    obtain ⟨hmem,hno⟩ := Finset.mem_filter.mp hu
    exact (classify large (all u hmem)).resolve_left hno)
  have eq := Finset.card_filter_add_card_filter_not (s := U) E
  rw [← eq, Nat.cast_add]
  exact add_le_add left right

end CollatzConjecture.CutEarly

/-!
# Combining the early and late contributions

For the late term, the tangent bound on the logarithm at 31·10⁹
absorbs the polynomial factor on the entire upper interval.
-/

namespace CollatzConjecture.CutFinish

open Real CrossLog

theorem prefactor (M : ℕ) (big : 10^9 ≤ M) :
    0.403 * (M:ℝ) * (beta * 1.403 * (M:ℝ) + 1) * (75 * (M:ℝ)) ≤
      25 * (M:ℝ)^3 := by
  have hm : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have hu : lam ≤ 1.584963 := CrossNumerics.lam_bounds.2
  have hb : beta ≤ 0.584963 := by unfold beta; linarith only [hu]
  have h : beta * 1.403 * (M:ℝ) + 1 ≤ 0.821 * (M:ℝ) := by
    linarith only [hm, mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) M)]
  calc
    _ ≤ 0.403 * (M:ℝ) * (0.821 * (M:ℝ)) * (75 * (M:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ (M:ℝ)^3 by positivity]

theorem small (M : ℝ) (hm : M ≤ 31*10^9) :
    (3:ℝ)^M ≤ 2 * 3^(0.99999999998*M) := by
  have h : (3:ℝ)^(0.62:ℝ) ≤ 2 := by
    apply (log_le_log_iff (by positivity) (by norm_num)).mp
    rw [log_rpow (by norm_num)]
    linarith only [log_three_lt_d9, log_two_gt_d9]
  calc
    _ ≤ (3:ℝ)^(0.62 + 0.99999999998*M) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm])
    _ ≤ _ := by
      rw [rpow_add (by norm_num)]
      exact mul_le_mul_of_nonneg_right h (by positivity)

theorem early (M : ℝ) (hm : 31*10^9 ≤ M) :
    4*(3:ℝ)^(0.99999999982*M) ≤ 3^(0.99999999998*M) := by
  have h : (4:ℝ) ≤ (3:ℝ)^(4:ℝ) := by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  calc
    _ ≤ (3:ℝ)^(4:ℝ) * 3^(0.99999999982*M) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [← rpow_add (by norm_num)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hm])

theorem late (M : ℝ) (hm : 31*10^9 ≤ M) :
    25*M^3*(3:ℝ)^(0.9999999975*M) ≤ 3^(0.99999999998*M) := by
  have hp : 0 < M := by linarith only [hm]
  have h25 : log 25 ≤ 3 * log 3 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 25) (by norm_num : (25:ℝ) ≤ 3^3)
    rw [log_pow] at h
    norm_num at h
    exact h
  have hB : log (31*10^9) ≤ 22 * log 3 := by
    have h := log_le_log (by norm_num : (0:ℝ) < 31*10^9)
      (by norm_num : (31:ℝ)*10^9 ≤ 3^22)
    rw [log_pow 3] at h
    push_cast at h
    exact h
  have ht := log_le_sub_one_of_pos (show 0 < M / (31*10^9) by positivity)
  rw [log_div hp.ne' (by norm_num), show (31:ℝ)*10^9 = 31000000000 by norm_num] at ht
  rw [show (31:ℝ)*10^9 = 31000000000 by norm_num] at hB
  have h3 : 1 ≤ log 3 := by linarith only [log_three_gt_d9]
  have hlow := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 0.00000000248*M by positivity)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_rpow (by norm_num), log_rpow (by norm_num)]
  push_cast
  linarith only [ht, h25, hB, hlow, log_three_lt_d9, hm]

theorem two (M : ℕ) (u : ℝ) (trivial : u ≤ 3^(M:ℝ))
    (bound : 10^9 ≤ M → u ≤ 4*3^(0.99999999982*(M:ℝ)) +
      25*(M:ℝ)^3*3^(0.9999999975*(M:ℝ))) :
    u ≤ 2*3^(0.99999999998*(M:ℝ)) := by
  rcases le_total (M:ℝ) (31*10^9) with hm | hm
  · exact trivial.trans (small M hm)
  · have hbig : (10:ℝ)^9 ≤ M := by linarith only [hm]
    exact (bound (by exact_mod_cast hbig)).trans
      ((add_le_add (early M hm) (late M hm)).trans_eq (by ring))

end CollatzConjecture.CutFinish

/-!
# Summing the late groups

Each padded record needs two indices, the total odd count r and the
displacement length a. There are at most 0.403 M choices of the first
index and at most β·1.403 M + 1 choices of the second. The group hypothesis
is required only above the threshold at which the large-M proof applies.
-/

namespace CollatzConjecture.CutLate

open Finset CutEarly CrossLog WideData

/-- The remaining input for a fixed pair of indices. -/
abbrev Groups (M : ℕ) : Prop :=
  ∀ r a : ℕ, M < r → (r:ℝ) ≤ 1.403*M →
    ∀ V : Finset ℕ, (∀ u ∈ V, Padded M r a u) →
      (V.card:ℝ) ≤ 75*(M:ℝ)*3^(0.9999999975*(M:ℝ))

noncomputable def indices (M : ℕ) : Finset (ℕ × ℕ) :=
  Ioc M ⌊1.403 * (M:ℝ)⌋₊ ×ˢ range (⌊beta * 1.403 * (M:ℝ)⌋₊ + 1)

variable {M r a u : ℕ}

theorem mem_indices (h : Padded M r a u) : (r,a) ∈ indices M := by
  obtain ⟨_,_,lo,hi,space,_⟩ := h
  have hlen : r ≤ WidePad.size r := by omega
  have ha : (a:ℝ) ≤ beta * 1.403 * M :=
    (Nat.cast_le.mpr (show a ≤ WidePad.size r - r by omega)).trans
      (CrossScale.doubles (WidePad.scale r).1 hlen hi)
  exact mem_product.mpr ⟨mem_Ioc.mpr ⟨lo, Nat.le_floor hi⟩,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ha))⟩

theorem card_indices (M : ℕ) :
    ((indices M).card:ℝ) ≤ 0.403*(M:ℝ)*(beta*1.403*(M:ℝ)+1) := by
  have hb : 0 ≤ beta := by
    have h : 1.584962 ≤ lam := CrossNumerics.lam_bounds.1
    unfold beta
    linarith only [h]
  have hm : M ≤ ⌊1.403*(M:ℝ)⌋₊ :=
    Nat.le_floor (by linarith only [Nat.cast_nonneg (α := ℝ) M])
  rw [indices, card_product, Nat.card_Ioc, card_range, Nat.cast_mul,
    Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
  have hl : (⌊1.403*(M:ℝ)⌋₊:ℝ) ≤ 1.403*M := Nat.floor_le (by positivity)
  have hr : (⌊beta*1.403*(M:ℝ)⌋₊:ℝ) ≤ beta*1.403*M := Nat.floor_le (by positivity)
  exact mul_le_mul (by linarith only [hl]) (by linarith only [hr]) (by positivity)
    (by positivity)

theorem late (big : 10^9 ≤ M) (group : Groups M) (V : Finset ℕ)
    (all : ∀ u ∈ V, ∃ r a, Padded M r a u) :
    (V.card:ℝ) ≤ 25*(M:ℝ)^3 * 3^(0.9999999975*(M:ℝ)) := by
  let B := (3:ℝ)^(0.9999999975*(M:ℝ))
  have bound : (V.card:ℝ) ≤ (indices M).card * (75*(M:ℝ)*B) := by
    refine WideTotal.cover (fun p u => Padded M p.1 p.2 u) ?_ ?_
    · intro u hu
      obtain ⟨r,a,h⟩ := all u hu
      exact ⟨(r,a), mem_indices h, h⟩
    · rintro ⟨r,a⟩ hp W _ h
      obtain ⟨lo,hr⟩ := mem_Ioc.mp (mem_product.mp hp).1
      have hi : (r:ℝ) ≤ 1.403*M :=
        (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))
      exact group r a lo hi W h
  have hB : 0 ≤ B := by unfold B; positivity
  refine bound.trans ((mul_le_mul_of_nonneg_right (card_indices M) (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (CutFinish.prefactor M big) hB

theorem two {U : Finset ℕ}
    (group : 10^9 ≤ M → Groups M) (all : ∀ u ∈ U, Supported 1.403 M u) :
    (U.card:ℝ) ≤ 2 * 3^(0.99999999998*(M:ℝ)) := by
  refine CutFinish.two M U.card ?_ ?_
  · have sub : U ⊆ range (3^M) := fun u hu => mem_range.mpr (all u hu).2.1
    have h := card_le_card sub
    rw [card_range] at h
    rw [Real.rpow_natCast]
    exact_mod_cast h
  · intro big
    exact CutEarly.combine (by omega) all (late big (group big))

end CollatzConjecture.CutLate

/-! # Shared integer bounds for a group of padded records

Round the prefix gain cap up to one common integer G. The integral
offset estimate for at most 2M ordinary odd steps gives R = 1 + M G,
which still fits the required real bound.
-/

namespace CollatzConjecture.CutRecords

open CrossLog FitsBinaryFamily WidePrefix

variable {M r a : ℕ}

theorem extract (big : 10^9 ≤ M) (long : M < r) (excess : (r:ℝ) ≤ 1.403*M)
    {V : Finset ℕ} (paid : ∀ u ∈ V, CutEarly.Padded M r a u) :
    ∃ (N : ℕ) (R : ℤ) (digits w : ℕ → List Bool),
      0 ≤ R ∧ (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)) ∧
      (2:ℤ)^N ≤ 3^r ∧ (3:ℤ)^r < 2^(N+1) ∧
      (∀ u ∈ V, Record (4*M+82) N a M r R (u:ℤ) (bits (digits u)) (w u)) ∧
      (∀ u ∈ V, (digits u).length = a) ∧
      (∀ u ∈ V, ∀ j ≤ (w u).length, (3:ℝ)^((w u).take j).count true ≤
        2^(beta + 0.0000000002*(M:ℝ)) * 2^(a+j)) := by
  let T := (2:ℝ)^(0.0000000002*(M:ℝ))
  let G : ℤ := ⌈(3/2:ℝ)*T⌉
  let R := 1 + (M:ℤ)*G
  have t : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
  have low : (3/2:ℝ)*T ≤ G := Int.le_ceil _
  have high : (G:ℝ) < (3/2:ℝ)*T+1 := Int.ceil_lt_add_one _
  have g : (1:ℤ) ≤ G := by exact_mod_cast (show (1:ℝ) ≤ G by linarith only [low,t])
  have mm : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have pos : 0 ≤ R := by
    unfold R
    positivity
  have size : (R:ℝ) ≤ 3*(M:ℝ)*T := by
    unfold R
    push_cast
    linarith only [mm, mul_le_mul_of_nonneg_left high.le (Nat.cast_nonneg (α := ℝ) M),
      mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) M)]
  have cnt : r ≤ 2*M := by
    have lt : (M:ℝ) < r := by exact_mod_cast long
    exact_mod_cast (show (r:ℝ) ≤ 2*M by linarith only [lt,excess])
  have chosen := fun u hu => (paid u hu).2.2.2.2.2
  choose! digits w data using chosen
  obtain ⟨scale,pad⟩ := WidePad.scale r
  refine ⟨WidePad.size r,R,digits,w,pos,size,scale,pad,?_,fun u hu => (data u hu).1,
    fun u hu => (data u hu).2.2.2.2⟩
  intro u hu
  obtain ⟨width,len,odds,legal,cap⟩ := data u hu
  have hd := bits_bounds (digits u)
  rw [width] at hd
  have gain (j : ℕ) (hj : j ≤ (w u).length) :
      (3:ℤ)^((w u).take j).count true ≤ G * 2^(a+j) := by
    have h := cap j hj
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), WideRecords.beta_power] at h
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right low (by positivity))
  have bound := FitsBinaryGain.bound (by rwa [odds] : (w u).count true ≤ 2*M) hd.1 hd.2 g gain
  rw [len] at bound
  refine ⟨len,odds,?_,legal,?_⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg u)]
    exact_mod_cast (paid u hu).2.1.le
  · rw [abs_of_nonneg bound.1]
    exact bound.2

end CollatzConjecture.CutRecords

/-!
# Counting paid contacts through excess 1.403 M

Test one common deletion, then use the very first collision to define
the slope and a shorter injective deletion. In the short suffix case,
an initial segment either fixes enough ternary digits by itself or
removes enough non-odd positions to bias the middle bits.
-/
namespace CollatzConjecture.OneCut

open Finset FitsBinaryFamily WidePrefix FitsShortEncoding
open CrossLog (alpha beta c)

variable {M r x J m N a : ℕ} {R A B : ℤ} {U : Finset ℕ}
  {digits w : ℕ → List Bool}

private theorem row (big : 10^9 ≤ M) (hx : 1 ≤ x)
    (cases : (r:ℝ) ≤ 1.354*M ∨
      ((r:ℝ) ≤ 1.396*M ∧ 0.067*(M:ℝ) ≤ x) ∨
      ((r:ℝ) ≤ 1.4026*M ∧ 0.072*(M:ℝ) ≤ x) ∨
      ((r:ℝ) ≤ 1.403*M ∧ 0.0723383*(M:ℝ) ≤ x)) :
    ∃ l : ℕ, l ≤ x-1 ∧ l ≤ M ∧ (l = 0 ∨ 0.06*(M:ℝ) ≤ l) ∧
      beta*r - 0.3908*l ≤ 0.7924326*(M:ℝ) + 0.7816 := by
  have hM : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have hi : beta ≤ 0.584962502 := by
    unfold beta CrossLog.lam
    have h : Real.log 3 / Real.log 2 ≤ 1.584962502 := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      linarith only [Real.log_three_lt_d9,Real.log_two_gt_d9]
    linarith only [h]
  have scale := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) r)
  rcases cases with first|rest
  · refine ⟨0, Nat.zero_le _, Nat.zero_le _, Or.inl rfl, ?_⟩
    rw [Nat.cast_zero]
    linarith only [scale,first,hM]
  refine ⟨min M (x-1),min_le_right _ _,min_le_left _ _, Or.inr ?_,?_⟩
  · rw [Nat.cast_min,Nat.cast_sub hx,Nat.cast_one]
    apply le_min
    · linarith only [hM]
    rcases rest with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩ <;> linarith only [h,hM]
  · rw [Nat.cast_min,Nat.cast_sub hx,Nat.cast_one]
    rcases rest with ⟨hr,h⟩|⟨hr,h⟩|⟨hr,h⟩ <;>
      rcases min_choice (M:ℝ) ((x:ℝ)-1) with e|e <;>
      rw [e] <;> linarith only [hr,h,hM,scale]

private theorem collision
    (big : 10^9 ≤ M) (excess : (r:ℝ) ≤ 1.403*M) (pos : 0 ≤ R)
    (size : (R:ℝ) ≤ 3*(M:ℝ)*(2:ℝ)^(0.0000000002*(M:ℝ)))
    (hx : 1 ≤ x) (xJ : x ≤ J) (fits : J ≤ N) (le : m ≤ N-J)
    (low : (2:ℤ)^(J+m) ≤ 2^x*3^M) (high : 2^x*(3:ℤ)^M < 2^(J+m+1))
    (scale : (2:ℤ)^N ≤ 3^r) (oddA : ¬(2:ℤ) ∣ A) (oddB : ¬(2:ℤ) ∣ B)
    (ca : |A| ≤ R*2^x) (cb : |B| * 2^J ≤ 2^x*(3:ℤ)^M)
    (slope : (3:ℤ)^r ∣ 2^(4*M+82+J)*B-A)
    (records : ∀ i ∈ U, Record (4*M+82) N a M r R (i:ℤ) (bits (digits i)) (w i))
    (width : ∀ i ∈ U, (digits i).length = a)
    (delete : (U : Set ℕ).InjOn (fun i => (digits i ++ w i).drop (x-1)))
    (cap : ∀ i ∈ U, ∀ j ≤ (w i).length,
      (3:ℝ)^((w i).take j).count true ≤ 2^(beta + 0.0000000002*(M:ℝ)) * 2^(a+j))
    (small : ∀ i ∈ U, 0 < (i:ℤ) ∧ (i:ℤ) < 3^M) :
    (U.card:ℝ) ≤ 75*(M:ℝ)*3^(0.9999999975*(M:ℝ)) := by
  have hM : (10:ℝ)^9 ≤ M := by exact_mod_cast big
  have len := CrossScale.lengths hx xJ low
  rcases le_or_gt (0.00001*(M:ℝ)) m with large|tiny
  · have h := CutMiddle.count (P := 1/2) big pos size xJ fits le high scale oddB ca cb slope
      records width delete cap le_rfl (by norm_num) (fun _ _ _ _ => CutRate.uniform len large)
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity))
  obtain ⟨l,right,lM,thick,budget⟩ := row big hx
    (CutSeparate.cases_bound rfl big size low high oddA oddB ca cb slope tiny excess)
  let E (i : ℕ) := ((l-((w i).take (l-a)).count true:ℕ):ℝ) < 0.3908*l
  have left : ((U.filter E).card:ℝ) ≤ 3^(0.9999999975*(M:ℝ)) := by
    rcases thick with e|hl
    · have empty : U.filter E = ∅ := by
        ext i
        simp [E,e]
      rw [empty,card_empty,Nat.cast_zero]
      positivity
    have sub := filter_subset E U
    refine (CutPrefix.count_int_real (U := U.filter E) (d := l)
      (fun i hi => records i (sub hi)) (fun i hi => width i (sub hi))
      (fun i hi => small i (sub hi)) (fun _ _ _ _ he => Int.ofNat_inj.mp he)
      (by omega) lM (fun i hi => (show E i from (mem_filter.mp hi).2).le)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hl,hM])
  have sub := filter_subset (fun i => ¬ E i) U
  have rightCount := CutMiddle.count (P := 0.50003) (U := U.filter fun i => ¬ E i)
    big pos size xJ fits le high scale oddB ca cb slope
    (fun i hi => records i (sub hi)) (fun i hi => width i (sub hi))
    (delete.mono (show (↑(U.filter fun i => ¬ E i) : Set ℕ) ⊆ ↑U from fun _ hi => sub hi))
    (fun i hi => cap i (sub hi)) (by norm_num) (by norm_num) (by
      intro i hi b eq
      have hz := not_lt.mp (show ¬ E i from (mem_filter.mp hi).2)
      have rem := CutMiddle.removed (records i (sub hi)) (width i (sub hi)) scale xJ fits right eq
      exact CutRate.biased len (by linarith only [hz,rem,budget]))
  rw [← card_filter_add_card_filter_not (s := U) E,Nat.cast_add]
  refine (add_le_add left rightCount).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)

theorem groups (big : 10^9 ≤ M) : CutLate.Groups M := by
  intro r a long excess V paid
  obtain ⟨N,R,ds,v,pos,size,scale,pad,records,width,cap⟩ :=
    CutRecords.extract big long excess paid
  have small : ∀ i ∈ V, 0 < (i:ℤ) ∧ (i:ℤ) < 3^M := by
    intro i hi
    exact_mod_cast And.intro (paid i hi).1 (paid i hi).2.1
  have lift : (V : Set ℕ).InjOn (fun i : ℕ => (i:ℤ)) :=
    fun _ _ _ _ h => Int.ofNat_inj.mp h
  obtain ⟨q, cut, room, length⟩ := CutLabel.choose_q long pad
  rcases CutLabel.encode scale cut room records width small lift with
    delete|⟨x,J,m,A,B,hx,_,xJ,fits,le,low,high,oddA,oddB,ca,cb,slope,delete⟩
  · exact (CutLabel.direct big length scale records width cap delete).trans
      (mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) M]) (by positivity))
  exact collision big excess pos size hx xJ fits le low high scale oddA oddB ca cb slope
    records width delete cap small

theorem split_bound (big : 10^9 ≤ M) (all : ∀ u ∈ U, WideData.Supported 1.403 M u) :
    (U.card:ℝ) ≤ 4*3^(0.99999999982*(M:ℝ)) + 25*(M:ℝ)^3*3^(0.9999999975*(M:ℝ)) :=
  CutEarly.combine (by omega) all (CutLate.late big (groups big))

theorem count (all : ∀ u ∈ U, WideData.Supported 1.403 M u) :
    (U.card:ℝ) ≤ 2*3^(0.99999999998*(M:ℝ)) :=
  CutLate.two groups all

open Function

theorem explicit_count {M : ℕ} {U : Finset ℕ}
    (all : ∀ u ∈ U, 0 < u ∧ u < 3^M ∧ ∃ m mq q j y : ℕ,
      m+1 = 2^(4*M+82)*u ∧ q ≤ 4*M+82 ∧
      2^q*(mq+1) = 3^q*(m+1) ∧ 5308443*y ≤ 4*m+2 ∧
      shortcutStep^[j] y = mq ∧ q+M < shortcutOddCount j y ∧
      1000*shortcutOddCount j y ≤ 1000*q+1403*M) :
    (U.card:ℝ) ≤ 2*(3:ℝ)^(0.99999999998*(M:ℝ)) := by
  apply count
  intro u hu
  obtain ⟨pos,top,m,mq,q,j,y,ex,hq,eq,pay,hit,lo,hi⟩ := all u hu
  refine ⟨pos,top,m,mq,q,j,y,ex,hq,eq,pay,hit,by omega,?_⟩
  have h : (1000:ℝ)*((shortcutOddCount j y-q:ℕ):ℝ) ≤ 1403*(M:ℝ) := by
    exact_mod_cast (show 1000*(shortcutOddCount j y-q) ≤ 1403*M by omega)
  linarith only [h]

end CollatzConjecture.OneCut

/-! # Occupancy through excess 1.403 (N+5)

The additional occupied cells above the old cap arise from supported
lifts. Counting these lifts also gives a finite upper bound when combined
with the mass estimate for witnesses of excess at most N+5.
-/

namespace CollatzConjecture.CutLimit

open Function Finset Filter CellBase Real ShallowTail
open scoped Topology

def Pay (N k : ℕ) : Prop :=
  SparseCylinderFitsCount.Fits N k ∧ ∃ q mq j y : ℕ, q ≤ 4*N+102 ∧
    2^q*(mq+1) = 3^q*(972*k+67+1) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
    shortcutStep^[j] y = mq ∧ 10000*shortcutOddCount j y ≤ 10000*q+14030*(N+5)

def Occupied (N d a : ℕ) : Prop := ∃ k, k % 3^d = a ∧ Pay N k

variable {N d k : ℕ}

private theorem extend (p : WideCells.Pay N k) : Pay N k := by
  obtain ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct⟩ := p
  refine ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct.trans ?_⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 13500 ≤ 14030)) _

private theorem shallow (p : RiseProjection.AnyHeight N k) : WideCells.Pay N k := by
  obtain ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct⟩ := p
  refine ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,(Nat.mul_le_mul_left 10000 ct).trans ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 10000 ≤ 13500)) _

theorem split (p : Pay N k) :
    RiseProjection.AnyHeight N k ∨ WideData.Supported 1.403 (N+5) (RiseCount.number N k) := by
  obtain ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,ct⟩ := p
  rcases le_or_gt (shortcutOddCount j y) (q+(N+5)) with low | high
  · exact .inl ⟨fit,q,mq,j,y,cap,rise,pos,cash,hit,low⟩
  obtain ⟨height,hu,lt⟩ := RiseCount.data fit
  refine .inr ⟨hu,lt,972*k+67,mq,q,j,y,height,by omega,rise,by omega,hit,by omega,?_⟩
  have excess : 1000*(shortcutOddCount j y-q) ≤ 1403*(N+5) := by omega
  have cast : 1000*((shortcutOddCount j y-q:ℕ):ℝ) ≤ 1403*((N+5:ℕ):ℝ) := by
    exact_mod_cast excess
  linarith only [cast]

private theorem low_count (hd : 11 ≤ d) (hn : d ≤ N) {L : Finset ℕ}
    (paid : ∀ a ∈ L, ∃ k, k % 3^d = a ∧ RiseProjection.AnyHeight N k) :
    (L.card:ℝ) ≤ (32/5308443^2:ℝ)*3^(d+5) + 5*(3:ℝ)^(0.964*((N+5:ℕ):ℝ)) := by
  choose! k addr ok using paid
  have inj : Set.InjOn k (↑L) := by
    intro a ha b hb eq
    rw [← addr a ha, ← addr b hb, eq]
  have distinct : Set.InjOn (fun x => x % 3^d) (↑(L.image k)) := by
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    change k a % 3^d = k b % 3^d at eq
    rw [addr a ha, addr b hb] at eq
    exact congrArg k eq
  rw [← card_image_of_injOn inj]
  refine RiseFlexSmall.sharp (by omega) hn distinct ?_
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact ok a ha

private theorem normalize (hd : 11 ≤ d) (c t : ℝ) :
    c * 3^t / (3:ℝ)^(d-11) = c*3^16*3^(t-((d+5:ℕ):ℝ)) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 3), Real.rpow_natCast,
    show (3:ℝ)^(d+5) = 3^(d-11)*3^16 by rw [← pow_add,show d-11+16=d+5 by omega]]
  field_simp

/-- A finite comparison with the old cap and an independent absolute upper
bound. The second estimate counts every occupied address only once. -/
theorem compare (hd : 11 ≤ d) (hn : d ≤ N) :
    actual WideCells.Occupied N d ≤ actual Occupied N d ∧
    actual Occupied N d ≤ actual WideCells.Occupied N d +
      2*3^16*(3:ℝ)^(0.99999999998*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) ∧
    actual Occupied N d ≤ (32*3^16/5308443^2:ℝ) +
      7*3^16*(3:ℝ)^(0.99999999998*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) := by
  classical
  let cells (occ : ℕ → ℕ → ℕ → Prop) :=
    (range (3^d)).filter fun a => a % 3^11 = 1 ∧ occ N d a
  let L := cells (fun n j a => ∃ k, k % 3^j = a ∧ RiseProjection.AnyHeight n k)
  let V := (range (3^(N+5))).filter (WideData.Supported 1.403 (N+5))
  let address := fun u : ℕ => ((2^(4*(N+5)+82)*u-68)/972)%3^d
  have lo : cells WideCells.Occupied ⊆ cells Occupied := by
    intro a ha
    obtain ⟨rng,cyl,k,addr,p⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨rng,cyl,k,addr,extend p⟩
  have sub : L ⊆ cells WideCells.Occupied := by
    intro a ha
    obtain ⟨rng,cyl,k,addr,p⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨rng,cyl,k,addr,shallow p⟩
  have hi : cells Occupied ⊆ L ∪ V.image address := by
    intro a ha
    obtain ⟨rng,cyl,k,addr,p⟩ := mem_filter.mp ha
    rcases split p with old | extra
    · exact mem_union_left _ (mem_filter.mpr ⟨rng,cyl,k,addr,old⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨RiseCount.number N k,
        mem_filter.mpr ⟨mem_range.mpr extra.2.1,extra⟩,?_⟩)
      unfold address
      rw [← (RiseCount.data p.1).1, show (972*k+67+1-68)/972 = k by omega, addr]
  have count : (cells Occupied).card ≤ L.card + V.card :=
    (card_le_card hi).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  have real : ((cells Occupied).card:ℝ) ≤ (L.card:ℝ) + (V.card:ℝ) := by exact_mod_cast count
  have high := OneCut.count (U := V) (fun _ h => (mem_filter.mp h).2)
  have low := low_count (L := L) hd hn (fun _ h => (mem_filter.mp h).2.2)
  have pos : (0:ℝ) ≤ 3^(d-11) := by positivity
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card lo)) pos, ?_, ?_⟩
  · have h := real.trans (add_le_add (Nat.cast_le.mpr (card_le_card sub)) high)
    refine (div_le_div_of_nonneg_right h pos).trans_eq ?_
    rw [add_div, normalize hd]
    rfl
  · have h := real.trans (add_le_add low high)
    refine (div_le_div_of_nonneg_right h pos).trans ?_
    rw [add_div, add_div, normalize hd, normalize hd]
    have first : (32/5308443^2:ℝ)*3^(d+5)/3^(d-11) = (32*3^16/5308443^2:ℝ) := by
      rw [show (3:ℝ)^(d+5) = 3^(d-11)*3^16 by rw [← pow_add,show d-11+16=d+5 by omega]]
      field_simp
    rw [first,add_assoc]
    refine add_le_add le_rfl ?_
    have exp : (3:ℝ)^(0.964*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) ≤
        3^(0.99999999998*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [Nat.cast_nonneg (α:=ℝ) (N+5)])
    linarith only [exp]

private theorem exponent
    (dep : 99999999999*(N+5) ≤ 100000000000*(d+5)) :
    0.99999999998*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ) ≤ -0.00000000001*((N+5:ℕ):ℝ) := by
  have h : (99999999999:ℝ)*((N+5:ℕ):ℝ) ≤ 100000000000*((d+5:ℕ):ℝ) := by
    exact_mod_cast dep
  linarith only [h]

/-- The finite 1/20000 bound holds, in particular, for all M=N+5 ≥ 10^13
at the stated depths. -/
theorem finite (large : 4*10^12 ≤ N+5) (hn : d ≤ N)
    (dep : 99999999999*(N+5) ≤ 100000000000*(d+5)) :
    actual Occupied N d < (1:ℝ)/20000 := by
  have hd : 11 ≤ d := by omega
  have hm : (4:ℝ)*10^12 ≤ ((N+5:ℕ):ℝ) := by exact_mod_cast large
  have exp : (3:ℝ)^(0.99999999998*((N+5:ℕ):ℝ)-((d+5:ℕ):ℝ)) ≤
      (3:ℝ)^(-((40:ℕ):ℝ)) := by
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    rw [show ((40:ℕ):ℝ) = 40 by norm_num]
    linarith only [hm,exponent dep]
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 3),rpow_natCast] at exp
  refine lt_of_le_of_lt (compare hd hn).2.2 ?_
  refine lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left exp (by norm_num : (0:ℝ) ≤ 7*3^16))) ?_
  norm_num

theorem main {d : ℕ → ℕ} {D : ℝ} (lim : Tendsto frac atTop (𝓝 D))
    (depth : ∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
      99999999999*(n+5) ≤ 100000000000*(d n+5)) :
    Tendsto (fun n => actual Occupied n (d n)) atTop (𝓝 D) := by
  have old := CellWide.main (d := d) lim (by
    filter_upwards [depth] with n h
    exact ⟨h.1,h.2.1,by omega⟩)
  let t : ℝ := 3^(-0.00000000001:ℝ)
  have ht : t < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have err : Tendsto (fun n : ℕ => (2*3^16:ℝ)*t^(n+5)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold t; positivity) ht).comp
        (tendsto_add_atTop_nat 5)).const_mul (2*3^16:ℝ)
  have ub := old.add err
  rw [add_zero] at ub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' old ub ?_ ?_
  · filter_upwards [depth] with n h
    exact (compare h.1 h.2.1).1
  · filter_upwards [depth] with n h
    refine (compare h.1 h.2.1).2.1.trans (add_le_add le_rfl ?_)
    change _ ≤ (2*3^16:ℝ)*t^(n+5)
    unfold t
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
      (exponent h.2.2)) (by positivity)

/-- The 1.403 cap shares the positive limiting fraction of the two
families in CommonLimit. -/
theorem occupancy : ∃ D : ℝ,
    (3:ℝ)^(-47:ℤ) ≤ D ∧ D ≤ (32*3^16/5308443^2:ℝ) ∧
    Tendsto frac atTop (𝓝 D) ∧
    (∀ d : ℕ, 11 ≤ d → frac d ≤ D ∧ D ≤ frac d + (7/9:ℝ)*theta^(d+5)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       999999*(n+5) ≤ 1000000*(d n+5)) →
       Tendsto (fun n => actual WideCells.Occupied n (d n)) atTop (𝓝 D)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       3^(n-d n) ≤ (n+5)^2) →
       Tendsto (fun n => actual MovingCap.Occupied n (d n)) atTop (𝓝 D)) ∧
    (∀ d : ℕ → ℕ, (∀ᶠ n : ℕ in atTop, 11 ≤ d n ∧ d n ≤ n ∧
       99999999999*(n+5) ≤ 100000000000*(d n+5)) →
       Tendsto (fun n => actual Occupied n (d n)) atTop (𝓝 D)) := by
  obtain ⟨D,lo,hi,lim,rate,wide,moving⟩ := CommonLimit.occupancy
  exact ⟨D,lo,hi,lim,rate,wide,moving,fun _ h => main lim h⟩

end CollatzConjecture.CutLimit
