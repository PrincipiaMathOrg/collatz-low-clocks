import Collatz.Community.Ledger.RowZeroLongRoutes

/-! # The factor-27 terminal slack of the row-zero 17-step suffix

Statement and enumeration by @konradburnik (n-b4d415246b, part lean-508d37db61d3).
If `B % 144 = 10`, `d ≤ 17` and `shortcutStep^[d] x = 9*B-1`, then the suffix has at
most `max 2 (d-3)` odd steps (at most one when `d = 1`). The proof runs the residue of
the endpoint modulo `3^4` backwards: an even step doubles it, an odd step needs residue
`2 mod 3` and divides `2r-1` by three, losing one ternary digit. `maxOdd d e r` is the
exact maximum of that backward game and is evaluated by `decide`.
Consequently `3^k * 2^17 ≤ 3^14 * 2^d`, and a terminal comparison through the least
clock `j ∈ [n, n+17]` gives the shifted terminal with exponent `oddCount n + 14`
instead of `oddCount n + 17`. Applied to `RowZeroLongRoutes`, the long paid parents are
at most twice the `+14` shifted-terminal word set (`long_routes_le_twice_14`), a subset of
`RowZeroLongRoutes.shiftedSet`. The untagged factor-one comparison is not claimed. -/

namespace CollatzConjecture.RowZeroSuffixSlack27
open Function
open FullHorizonOccupancy RegistryPhysicalWords ParityCylinder
open private bits_append from Collatz.Community.Ledger.RowZeroShortRoutes

/-- Backward residue game: the largest odd count of a length-`d` orbit whose endpoint is
`≡ r` modulo `3^e`. -/
def maxOdd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, 0, _ => d+1
  | d+1, e+1, r =>
    if r % 3 = 2 then
      max (maxOdd d (e+1) (2*r % 3^(e+1))) (maxOdd d e ((2*r-1)/3 % 3^e) + 1)
    else maxOdd d (e+1) (2*r % 3^(e+1))

theorem oddCount_add (n d y : ℕ) :
    shortcutOddCount (n+d) y = shortcutOddCount n y + shortcutOddCount d (shortcutStep^[n] y) := by
  rw [← bits_count, bits_append, List.count_append,
    bits_count, bits_count]

theorem oddCount_one (z : ℕ) : shortcutOddCount 1 z = if Even z then 0 else 1 := by
  by_cases h : Even z <;> simp [shortcutOddCount, h]

theorem oddCount_succ_last (d x : ℕ) :
    shortcutOddCount (d+1) x =
      shortcutOddCount d x + (if Even (shortcutStep^[d] x) then 0 else 1) := by
  rw [oddCount_add d 1 x, oddCount_one]

theorem maxOdd_sound (d : ℕ) :
    ∀ x e r, shortcutStep^[d] x ≡ r [MOD 3^e] → shortcutOddCount d x ≤ maxOdd d e r := by
  induction d with
  | zero => intro x e r _; simp [maxOdd, shortcutOddCount]
  | succ d ih =>
    intro x e r h
    cases e with
    | zero => simpa [maxOdd] using shortcutOddCount_le (d+1) x
    | succ e =>
      rw [iterate_succ_apply'] at h
      rw [oddCount_succ_last]
      by_cases hy : Even (shortcutStep^[d] x)
      · have hT : shortcutStep (shortcutStep^[d] x) = shortcutStep^[d] x / 2 := by
          simp [shortcutStep, hy]
        have y2 : shortcutStep^[d] x = 2 * shortcutStep (shortcutStep^[d] x) := by
          rw [hT]; obtain ⟨k, hk⟩ := hy; omega
        have hy' : shortcutStep^[d] x ≡ 2*r % 3^(e+1) [MOD 3^(e+1)] := by
          rw [y2]; exact (h.mul_left 2).trans (Nat.mod_modEq _ _).symm
        have bd := ih x (e+1) _ hy'
        rw [if_pos hy, Nat.add_zero]
        simp only [maxOdd]
        split_ifs
        · exact le_max_of_le_left bd
        · exact bd
      · have hT : 2 * shortcutStep (shortcutStep^[d] x) = 3 * shortcutStep^[d] x + 1 := by
          rw [shortcutStep, if_neg hy]; rw [Nat.even_iff] at hy; omega
        have r3 : r % 3 = 2 := by
          have h3 : shortcutStep (shortcutStep^[d] x) ≡ r [MOD 3] :=
            h.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero e))
          unfold Nat.ModEq at h3
          omega
        have hq : 3 * ((2*r-1)/3) = 2*r-1 := by omega
        have h2 : 3 * shortcutStep^[d] x + 1 ≡ 3 * ((2*r-1)/3) + 1 [MOD 3^(e+1)] := by
          rw [← hT, hq, show 2*r-1+1 = 2*r by omega]; exact h.mul_left 2
        have h3 := Nat.ModEq.add_right_cancel' 1 h2
        rw [pow_succ'] at h3
        have h4 := Nat.ModEq.mul_left_cancel' (by norm_num : (3:ℕ) ≠ 0) h3
        have h5 : shortcutStep^[d] x ≡ (2*r-1)/3 % 3^e [MOD 3^e] :=
          h4.trans (Nat.mod_modEq _ _).symm
        have bd := ih x e _ h5
        rw [if_neg hy]
        simp only [maxOdd, if_pos r3]
        exact le_max_of_le_right (by omega)

theorem maxOdd_table :
    ∀ d ≤ 17, maxOdd d 4 8 ≤ max 2 (d-3) ∧ maxOdd d 4 8 ≤ d ∧
      3^(maxOdd d 4 8) * 2^17 ≤ 3^14 * 2^d := by
  decide

/-- The row-zero upper endpoint is `8` modulo `81`. -/
theorem upper_mod (B : ℕ) (hB : B % 144 = 10) : 9*B-1 ≡ 8 [MOD 3^4] := by
  unfold Nat.ModEq; norm_num; omega

/-- konradburnik's finite suffix bound. -/
theorem suffix_odd_bound {B d x : ℕ} (hB : B % 144 = 10) (hd : d ≤ 17)
    (hit : shortcutStep^[d] x = 9*B-1) :
    shortcutOddCount d x ≤ max 2 (d-3) ∧ (d = 1 → shortcutOddCount d x ≤ 1) := by
  have s := maxOdd_sound d x 4 8 (by rw [hit]; exact upper_mod B hB)
  have t := maxOdd_table d hd
  exact ⟨s.trans t.1, fun h1 => by subst h1; exact shortcutOddCount_le 1 x⟩

/-- The exponent comparison `3^k * 2^17 ≤ 3^14 * 2^d` along the suffix. -/
theorem suffix_exponent {B d x : ℕ} (hB : B % 144 = 10) (hd : d ≤ 17)
    (hit : shortcutStep^[d] x = 9*B-1) :
    3^(shortcutOddCount d x) * 2^17 ≤ 3^14 * 2^d := by
  have s := maxOdd_sound d x 4 8 (by rw [hit]; exact upper_mod B hB)
  have t := (maxOdd_table d hd).2.2
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) s)).trans t

/-- Terminal transfer: a terminal comparison at the clock `j ∈ [n, n+17]` landing on a
row-zero upper endpoint gives the shifted terminal at `n` with exponent `+14`. -/
theorem terminal_shift {B y n j C D : ℕ} (hB : B % 144 = 10) (hnj : n ≤ j) (hj : j ≤ n+17)
    (last : shortcutStep^[j] y = 9*B-1)
    (term : C * 2^j ≤ D * 3^(shortcutOddCount j y)) :
    C * 2^(n+17) ≤ D * 3^(shortcutOddCount n y + 14) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnj
  have hit : shortcutStep^[d] (shortcutStep^[n] y) = 9*B-1 := by
    rw [← iterate_add_apply, Nat.add_comm d n, last]
  have ex := suffix_exponent hB (by omega) hit
  rw [oddCount_add] at term
  set a := shortcutOddCount n y
  set k := shortcutOddCount d (shortcutStep^[n] y)
  have key : (C * 2^(n+17)) * 2^d ≤ (D * 3^(a+14)) * 2^d := calc
    (C * 2^(n+17)) * 2^d = (C * 2^(n+d)) * 2^17 := by ring
    _ ≤ (D * 3^(a+k)) * 2^17 := Nat.mul_le_mul_right _ term
    _ = (D * 3^a) * (3^k * 2^17) := by ring
    _ ≤ (D * 3^a) * (3^14 * 2^d) := Nat.mul_le_mul_left _ ex
    _ = (D * 3^(a+14)) * 2^d := by ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- The row-zero long-route terminal with the sharpened exponent. -/
theorem long_terminal_14 {B y L j : ℕ} (hB : B % 144 = 10) (hnj : L-16 ≤ j) (hj : j ≤ L+1)
    (hL : 16 ≤ L) (last : shortcutStep^[j] y = 9*B-1)
    (term : 999*9*196609*2^j ≤ 1000*3^(shortcutOddCount j y)) :
    999*9*196609*2^(L-16+17) ≤ 1000*3^(shortcutOddCount (L-16) y + 14) :=
  terminal_shift hB hnj (by omega) last term


section Application
open Finset RegistryRowZeroWordCount FullHorizonOccupancy RowZeroShortRoutes RowZeroLongRoutes
open private Route shell shell_mem shell_prefix pos_iterate shortened band_floor
  from Collatz.Community.Ledger.RowZeroShortRoutes

noncomputable section

open scoped Classical in
/-- The shifted-terminal word set with exponent `oddCount (L-16) + 14`; the inputs, the
prefix gate and the terminal constant are those of `RowZeroLongRoutes.shiftedSet`. -/
def shiftedSet14 (L : ℕ) : Finset ℕ :=
  (Ico (2^(L-16)) (2^(L-16+1))).filter (fun x =>
    (∀ i, 0 < i → i ≤ L-16 → 1000*2^i < 1001*3^(shortcutOddCount i x)) ∧
    999*9*196609*2^(L-16+17) ≤ 1000*3^(shortcutOddCount (L-16) x+14))

theorem shiftedSet14_subset (L : ℕ) : shiftedSet14 L ⊆ shiftedSet L := by
  classical
  intro x hx
  obtain ⟨mem, pre, term⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem, pre, term.trans (Nat.mul_le_mul_left _ ?_)⟩
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem long_word14 {L B j : ℕ} (hl : 40 ≤ L)
    (hb : B ∈ rowZeroBand L) (jbig : L-16 < j) (jlim : j ≤ L+1)
    (hr : Route B j) (least : ∀ i < j, ¬ Route B i) :
    ∃ y < 2^(L-16), shortcutStep^[j] y = 9*B-1 ∧ shell (L-16) y ∈ shiftedSet14 L := by
  classical
  have hB : B%144=10 := (mem_filter.mp hb).2.2.1
  obtain ⟨y,yp,paid,last⟩ := hr
  have band := mem_Ico.mp (mem_filter.mp hb).1
  have bf := (band_floor L hl).trans band.1
  have jp : 0 < j := by omega
  have overBudget (i : ℕ) (ip : 0 < i) (ij : i ≤ j) :
      B < 196609*shortcutStep^[i] y :=
    shortened least (pos_iterate yp i) ij ip last
  have stepPaid : B < 196609*shortcutStep y := by simpa using overBudget 1 (by decide) jp
  have oneBound : 2*shortcutStep y ≤ 3*y+1 := by rw [shortcutStep]; split <;> omega
  have ylarge : 2000*(L+1) ≤ y := by omega
  have input (i : ℕ) (hi : i ≤ j) : y ≤ shortcutStep^[i] y := by
    cases i with
    | zero => exact le_rfl
    | succ i => have := overBudget (i+1) (by omega) hi; omega
  have bound (i : ℕ) (hi : i ≤ j) :
      1999*2^i*shortcutStep^[i] y ≤ 2000*3^(shortcutOddCount i y)*y :=
    prefix_growth L i y (by omega) (fun d hd => ylarge.trans (input d (by omega)))
  have ysmall : y < 2^(L-16) := by
    rw [show L+1=(L-16)+17 by omega,pow_add,show (2:ℕ)^17=131072 by decide] at band
    omega
  refine ⟨y,ysmall,last,mem_filter.mpr ⟨shell_mem ..,?_,?_⟩⟩
  · intro i ip ij
    rw [shell_prefix ij]
    have lc : (1999*2^i)*y ≤ (2000*3^(shortcutOddCount i y))*y :=
      (Nat.mul_le_mul_left _ (input i (by omega))).trans (bound i (by omega))
    have cmp := Nat.le_of_mul_le_mul_right lc yp
    have cp : 0 < (3:ℕ)^(shortcutOddCount i y) := by positivity
    omega
  · have growth := bound j le_rfl
    rw [last] at growth
    have cmp :
        (999*9*196609*2^j)*(2000*y) ≤
          (1000*3^(shortcutOddCount j y))*(2000*y) := calc
      _ = (999*9*(196609*y)*2000)*2^j := by ring
      _ ≤ (1000*1999*(9*B-1))*2^j := by apply Nat.mul_le_mul_right; omega
      _ = 1000*(1999*2^j*(9*B-1)) := by ring
      _ ≤ _ := by convert Nat.mul_le_mul_left 1000 growth using 1; ring
    have endAt := Nat.le_of_mul_le_mul_right cmp (by omega)
    rw [shell_prefix le_rfl]
    exact long_terminal_14 hB (by omega) jlim (by omega) last endAt

private theorem parent_words14 {L : ℕ} (hL : 40 ≤ L) (B : longParents L) :
    ∃ j, L-16 < j ∧ j ≤ L+1 ∧ ∃ y < 2^(L-16),
      shortcutStep^[j] y = 9*B.1-1 ∧ shell (L-16) y ∈ shiftedSet14 L := by
  classical
  obtain ⟨hb, ⟨i, il, existsRoute⟩, noShort⟩ := mem_filter.mp B.2
  let j := Nat.find (show ∃ j, Route B.1 j from ⟨i, existsRoute⟩)
  have path : Route B.1 j := Nat.find_spec _
  have small : j ≤ L+1 := (Nat.find_min' _ existsRoute).trans il
  have large : L-16 < j := by
    by_contra! h
    exact noShort ⟨j,h,path⟩
  exact ⟨j,large,small,long_word14 hL hb large small path (fun a ha => Nat.find_min _ ha)⟩

private theorem parent_profile14 {L B : ℕ} (hb : B ∈ longParents L) : B%144=10 := by
  classical
  have band := (mem_filter.mp hb).1
  exact (mem_filter.mp band).2.2.1

/-- `RowZeroLongRoutes.long_routes_le_twice` with the terminal exponent `+14`. -/
theorem long_routes_le_twice_14 (L : ℕ) (hL : 40 ≤ L) :
    (longParents L).card ≤ 2*(shiftedSet14 L).card := by
  classical
  choose j jbig jlim y ysmall orbit good using fun B : longParents L => parent_words14 hL B
  let tag (B : longParents L) : Bool := decide (j B ≤ L-16+8)
  let target := (shiftedSet14 L).product (univ : Finset Bool)
  let f (B : longParents L) : target :=
    ⟨(shell (L-16) (y B),tag B),mem_product.mpr ⟨good B,mem_univ _⟩⟩
  have sameClock {B C : longParents L} (eq : y B = y C) (tags : tag B = tag C)
      (ord : j B ≤ j C) : j B = j C := by
    by_contra ne
    have d : 0 < j C-j B := by omega
    have path : shortcutStep^[j C-j B] (9*B.1-1)=9*C.1-1 := by
      rw [←orbit B,←iterate_add_apply,show j C-j B+j B=j C by omega,eq,orbit C]
    have space := upper_spacing (parent_profile14 B.2) (parent_profile14 C.2) d path
    have common : j B ≤ L-16+8 ↔ j C ≤ L-16+8 := by
      dsimp [tag] at tags
      simpa only [decide_eq_true_eq] using (Bool.eq_iff_iff.mp tags)
    have bb := jbig B
    have cl := jlim C
    by_cases h : j B ≤ L-16+8
    · have h' := common.mp h
      omega
    · have h' : ¬ j C ≤ L-16+8 := fun hc => h (common.mpr hc)
      omega
  have inj : Injective f := by
    intro B C eq
    have e := congrArg Subtype.val eq
    have val := congrArg Prod.fst e
    have tags := congrArg Prod.snd e
    change shell (L-16) (y B) = shell (L-16) (y C) at val
    have hx : y B = y C := by
      change 2^(L-16)+y B%2^(L-16)=2^(L-16)+y C%2^(L-16) at val
      rw [Nat.mod_eq_of_lt (ysmall B),Nat.mod_eq_of_lt (ysmall C)] at val
      omega
    have jc : j B = j C := by
      rcases le_total (j B) (j C) with h | h
      · exact sameClock hx tags h
      · exact (sameClock hx.symm tags.symm h).symm
    have ob := orbit B
    rw [hx,jc,orbit C] at ob
    apply Subtype.ext
    have bp := parent_profile14 B.2
    have cp := parent_profile14 C.2
    omega
  calc
    _ ≤ target.card := card_le_card_of_injective inj
    _ = _ := by dsimp [target]; rw [card_product]; simp [Nat.mul_comm]

end
end Application

#print axioms maxOdd_sound
#print axioms suffix_odd_bound
#print axioms suffix_exponent
#print axioms terminal_shift
#print axioms long_terminal_14
#print axioms shiftedSet14_subset
#print axioms long_routes_le_twice_14

end CollatzConjecture.RowZeroSuffixSlack27
