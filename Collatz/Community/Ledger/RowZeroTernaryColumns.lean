import Collatz.Community.Ledger.RowZeroShortEightfold
import Collatz.Community.Ledger.RowZeroBallotLeBand

namespace CollatzConjecture.RowZeroTernaryColumns

open Finset FullHorizonOccupancy RowZeroBallotConvolution

private abbrev tally := ballotCount RowZeroLongCertificate.gM

private theorem gate_previous {n k : ℕ} (hn : 7 ≤ n)
    (h : RowZeroLongCertificate.gM (n+1) k = true) :
    RowZeroLongCertificate.gM n k = true := by
  change decide (2^(n+1) < 3^k ∧ (n+1 ≤ 6 → k = n+1 - if 4 ≤ n+1 then 1 else 0)) = true at h
  change decide (2^n < 3^k ∧ (n ≤ 6 → k = n - if 4 ≤ n then 1 else 0)) = true
  exact decide_eq_true ⟨(Nat.pow_le_pow_right (by decide) (show n ≤ n+1 by omega)).trans_lt
    (of_decide_eq_true h).1, fun hn' => by omega⟩

/-- Counting an even letter after the fixed head corresponds to deleting it. -/
private theorem delete_even (n k : ℕ) (hn : 7 ≤ n) (hk : k < n) :
    (n-k-1) * tally n k ≤ (n-6) * tally (n-1) k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base =>
    have table : ∀ j : Fin 7, (7-j.val-1) * tally 7 j.val ≤ (7-6) * tally (7-1) j.val := by decide
    exact table ⟨k,hk⟩
  | succ n hn ih =>
    by_cases last : k = n
    · subst k
      simp
    have kn : k < n := by omega
    cases k with
    | zero =>
      have hp : 1 ≤ (2:ℕ)^(n+1) := Nat.one_le_pow _ _ (by decide)
      have bad : RowZeroLongCertificate.gM (n+1) 0 = false := by
        change decide (2^(n+1) < 3^0 ∧ (n+1 ≤ 6 → 0 = n+1 - if 4 ≤ n+1 then 1 else 0)) = false
        exact decide_eq_false (fun h => by simpa using not_lt_of_ge hp h.1)
      change (n+1-0-1) * ballotCount RowZeroLongCertificate.gM (n+1) 0 ≤ _
      rw [ballotCount, ite_eq_right (by rw [bad]; decide)]
      simp
    | succ k =>
      by_cases gate : RowZeroLongCertificate.gM (n+1) (k+1) = true
      · have prev := gate_previous hn gate
        have hc : tally (n+1) (k+1) = tally n (k+1) + tally n k := by
          change ballotCount _ (n+1) (k+1) = _
          rw [ballotCount, ite_eq_left gate]
        have pc : tally n (k+1) = tally (n-1) (k+1) + tally (n-1) k := by
          obtain ⟨d, rfl⟩ : ∃ d, n = d+1 := ⟨n-1, by omega⟩
          change ballotCount _ (d+1) (k+1) = _
          rw [ballotCount, ite_eq_left prev, Nat.add_sub_cancel]
        have one : n+1-(k+1)-1 = (n-(k+1)-1)+1 := by omega
        have two : n+1-(k+1)-1 = n-k-1 := by omega
        calc
          _ = tally n (k+1) + ((n-(k+1)-1)*tally n (k+1) + (n-k-1)*tally n k) := by
            rw [hc, Nat.mul_add, ← two, one, Nat.add_mul, Nat.one_mul]
            ring
          _ ≤ tally n (k+1) + ((n-6)*tally (n-1) (k+1) + (n-6)*tally (n-1) k) :=
            Nat.add_le_add_left (Nat.add_le_add (ih (k+1) kn) (ih k (by omega))) _
          _ = (n+1-6) * tally n (k+1) := by
            rw [← Nat.mul_add, ← pc, show n+1-6 = (n-6)+1 by omega, Nat.add_mul, Nat.one_mul]
            omega
          _ = _ := by rw [Nat.add_sub_cancel]
      · have hz : tally (n+1) (k+1) = 0 := by
          change ballotCount _ (n+1) (k+1) = 0
          rw [ballotCount, ite_eq_right gate]
        simp [hz]


private theorem tally_zero_of_lt {n k : ℕ} (h : n < k) : tally n k = 0 := by
  induction n generalizing k with
  | zero => simp [tally, ballotCount, show k ≠ 0 by omega]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have a : tally n (k+1) = 0 := ih (by omega)
      have b : tally n k = 0 := ih (by omega)
      change (if RowZeroLongCertificate.gM (n+1) (k+1) then
        tally n (k+1) + tally n k else 0) = 0
      simp [a, b]

private theorem tally_drop (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    tally m k ≤ tally (m-1) k + tally (m-1) (k-1) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  change (if RowZeroLongCertificate.gM (n+1) (j+1) then
    tally n (j+1) + tally n j else 0) ≤ tally n (j+1) + tally n j
  split <;> simp

private def terminalTally (m n k : ℕ) : ℕ :=
  if 2^(m+5) ≤ 3^k then tally n k else 0

private theorem endpoint_exists (m : ℕ) : ∃ k : ℕ, 2^(m+5) ≤ 3^k :=
  ⟨m+5, Nat.pow_le_pow_left (by decide) _⟩

private def endpoint (m : ℕ) : ℕ := Nat.find (endpoint_exists m)

private theorem terminal_iff (m k : ℕ) : 2^(m+5) ≤ 3^k ↔ endpoint m ≤ k := by
  constructor
  · exact Nat.find_min' (endpoint_exists m)
  · intro h
    exact (Nat.find_spec (endpoint_exists m)).trans (Nat.pow_le_pow_right (by decide) h)

set_option exponentiation.threshold 3000 in
set_option maxRecDepth 6000 in
private theorem endpoint_bound (m : ℕ) (hm : 2999 ≤ m) :
    endpoint m ≤ 7*(m/11) := by
  let d := m/11
  have dlow : 200 ≤ d := by dsimp [d]; omega
  have ml : m+5 ≤ 11*d+15 := by dsimp [d]; omega
  obtain ⟨j,dj⟩ : ∃ j, d = 200+j := ⟨d-200, by omega⟩
  apply (terminal_iff m _).mp
  calc
    _ ≤ 2^(11*d+15) := Nat.pow_le_pow_right (by decide) ml
    _ = 2^(11*200+15) * (2^11)^j := by
      rw [show 11*d+15 = (11*200+15)+11*j by omega, pow_add, pow_mul 2 11 j]
    _ ≤ 3^(7*200) * (3^7)^j := Nat.mul_le_mul
      (by decide : (2:ℕ)^(11*200+15) ≤ 3^(7*200))
      (Nat.pow_le_pow_left (by decide : (2:ℕ)^11 ≤ 3^7) _)
    _ = 3^(7*d) := by rw [show 7*d = 7*200+7*j by omega, pow_add, pow_mul 3 7 j]

private theorem low_weight (m k : ℕ) (hm : 2999 ≤ m)
    (hk : k ≤ endpoint m+2) :
    5*tally m k ≤ 14*tally (m-1) k := by
  have km : k ≤ 7*(m/11)+2 := by have := endpoint_bound m hm; omega
  have hcoef : 5*(m-6) ≤ 14*(m-k-1) := by omega
  have dele := delete_even m k (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left ?_ (show 0 < m-6 by omega)
  calc
    _ = (5*(m-6))*tally m k := by ring
    _ ≤ (14*(m-k-1))*tally m k := Nat.mul_le_mul_right _ hcoef
    _ = 14*((m-k-1)*tally m k) := by ring
    _ ≤ 14*((m-6)*tally (m-1) k) := Nat.mul_le_mul_left _ dele
    _ = _ := by ring

private def blendWeight (u k : ℕ) : ℕ :=
  if k ≤ u then 0 else if k = u+1 then 10 else if k = u+2 then 25 else 50

private theorem blend (m k : ℕ) (hm : 2999 ≤ m) :
    50 * terminalTally m m k +
      blendWeight (endpoint m) (k+1) * terminalTally m (m-1) k ≤
    150 * terminalTally m (m-1) k +
      blendWeight (endpoint m) k * terminalTally m (m-1) (k-1) := by
  by_cases hsmall : k < endpoint m
  · have hterm : ¬ 2^(m+5) ≤ 3^k := fun h => (not_le_of_gt hsmall) ((terminal_iff m k).mp h)
    simp only [terminalTally, ite_eq_right hterm, mul_zero, zero_add]
    exact Nat.zero_le _
  have ok : 2^(m+5) ≤ 3^k := (terminal_iff m k).mpr (by omega)
  by_cases hzero : k = endpoint m
  · have w0 : blendWeight (endpoint m) k = 0 := by simp [blendWeight, show k ≤ endpoint m by omega]
    have w1 : blendWeight (endpoint m) (k+1) = 10 := by
      simp [blendWeight, hzero]
    have low := low_weight m k hm (by omega)
    simp only [w0, w1, terminalTally, ite_eq_left ok, zero_mul, add_zero]
    omega
  have okprev : 2^(m+5) ≤ 3^(k-1) := (terminal_iff m _).mpr (by omega)
  have down := tally_drop m k (by omega) (by omega)
  by_cases hone : k = endpoint m + 1
  · have wa : blendWeight (endpoint m) k = 10 := by
      simp [blendWeight, hone]
    have wb : blendWeight (endpoint m) (k+1) = 25 := by
      simp [blendWeight, show k+1 = endpoint m+2 by omega]
    have low := low_weight m k hm (by omega)
    simp only [wa, wb, terminalTally, ite_eq_left ok, ite_eq_left okprev]
    omega
  by_cases htwo : k = endpoint m + 2
  · have wa : blendWeight (endpoint m) k = 25 := by
      simp [blendWeight, htwo]
    have wb : blendWeight (endpoint m) (k+1) = 50 := by
      simp only [blendWeight, ite_eq_right (show ¬ k+1 ≤ endpoint m by omega),
        ite_eq_right (show k+1 ≠ endpoint m+1 by omega),
        ite_eq_right (show k+1 ≠ endpoint m+2 by omega)]
    have low := low_weight m k hm (by omega)
    simp only [wa, wb, terminalTally, ite_eq_left ok, ite_eq_left okprev]
    omega
  have wa : blendWeight (endpoint m) k = 50 := by
    simp [blendWeight, show ¬ k ≤ endpoint m by omega, hone, htwo]
  have wb : blendWeight (endpoint m) (k+1) = 50 := by
    simp only [blendWeight, ite_eq_right (show ¬ k+1 ≤ endpoint m by omega),
        ite_eq_right (show k+1 ≠ endpoint m+1 by omega),
        ite_eq_right (show k+1 ≠ endpoint m+2 by omega)]
  simp only [wa, wb, terminalTally, ite_eq_left ok, ite_eq_left okprev]
  omega

private theorem shortening_bound (m : ℕ) (hm : 2999 ≤ m) :
    (∑ k ∈ range (m+1), terminalTally m m k) ≤
      3 * ∑ k ∈ range ((m-1)+1), terminalTally m (m-1) k := by
  let b := blendWeight (endpoint m)
  let N := terminalTally m (m-1)
  let W := terminalTally m m
  have hb : b 0 = 0 := by simp [b, blendWeight]
  have hsum : (∑ k ∈ range (m+1), (50*W k + b (k+1)*N k)) ≤
      ∑ k ∈ range (m+1), (150*N k + b k*N (k-1)) :=
    sum_le_sum (fun k _ => blend m k hm)
  have hshift1 : (∑ k ∈ range (m+1), b k*N (k-1)) = ∑ k ∈ range m, b (k+1)*N k := by
    rw [sum_range_succ']
    simp [hb]
  have hshift : (∑ k ∈ range (m+1), b k*N (k-1)) ≤ ∑ k ∈ range (m+1), b (k+1)*N k := by
    rw [hshift1, sum_range_succ]
    omega
  have hn : N m = 0 := by
    have hz : tally (m-1) m = 0 := tally_zero_of_lt (by omega)
    simp [N, terminalTally, hz]
  have hcut : (∑ k ∈ range (m+1), N k) = ∑ k ∈ range ((m-1)+1), N k := by
    rw [sum_range_succ, hn, add_zero, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  simp only [sum_add_distrib, ← mul_sum] at hsum
  rw [hcut] at hsum
  change (∑ k ∈ range (m+1), W k) ≤ 3 * ∑ k ∈ range ((m-1)+1), N k
  omega

open Function RegistryRowZeroWordCount RegistryPhysicalWords ParityCylinder
open private count_eq_card pass_iff from Collatz.Community.Ledger.RowZeroBallotConvolution

/-- The first free ternary digit on the literal canonically supported row. -/
noncomputable def column (L c : ℕ) : Finset ℕ :=
  (rowZeroBand L).filter (fun B => B % 432 = 10 + 144*c)

private def shortened (d : ℕ) : Finset ℕ :=
  (Ico (2^d) (2^(d+1))).filter (fun x =>
    prefixPass RowZeroLongCertificate.gM d x = true ∧ 2^(d+6) ≤ 3^(shortcutOddCount d x))

private theorem shortened_card (d : ℕ) :
    (∑ k ∈ range (d+1), terminalTally (d+1) d k) = (shortened d).card := by
  exact count_eq_card RowZeroLongCertificate.gM (fun k => 2^(d+6) ≤ 3^k) d

private theorem lift_to_column {d c x : ℕ} (hd : 6 ≤ d) (hc : c < 3) (hx : x ∈ shortened d) :
    ∃ B ∈ column (d+3) c, bits d (4*B-1) = bits d x := by
  classical
  have hxgood := (mem_filter.mp hx).2
  let D := (2:ℕ)^d
  let r := x % D
  have dp : 0 < D := Nat.two_pow_pos _
  have rp : r < D := Nat.mod_lt _ dp
  have cop : Nat.Coprime D 27 := (by decide : Nat.Coprime 2 27).pow_left d
  let z := Nat.chineseRemainder cop r (39+576*c)
  have zsmall : z.val < D*27 := Nat.chineseRemainder_lt_mul cop r (39+576*c) dp.ne' (by decide)
  let offset := D * (if 5*D ≤ z.val then 27 else 54)
  let n := z.val + offset
  have lim : 32*D ≤ n ∧ n < 59*D := by
    dsimp [n, offset]
    split <;> omega
  have byD : D ∣ offset := dvd_mul_right _ _
  have by27 : 27 ∣ offset := by
    dsimp [offset]
    split
    · exact dvd_mul_left 27 D
    · exact ⟨2*D, by ring⟩
  have nD : n ≡ r [MOD D] := calc
    n ≡ z.val + 0 [MOD D] := (Nat.modEq_zero_iff_dvd.mpr byD).add_left _
    _ ≡ r [MOD D] := by simpa only [add_zero] using z.prop.1
  have n27 : n ≡ 39+576*c [MOD 27] := calc
    n ≡ z.val + 0 [MOD 27] := (Nat.modEq_zero_iff_dvd.mpr by27).add_left _
    _ ≡ 39+576*c [MOD 27] := by simpa only [add_zero] using z.prop.2
  have hit : bits d n = bits d x := by
    apply bits_of_code
    rw [← parityCode_mod_pow d n, ← parityCode_mod_pow d x]
    congr 1
    change n % D = r
    exact nD.trans (Nat.mod_eq_of_lt rp)
  have odds (i : ℕ) (hi : i ≤ d) : shortcutOddCount i n = shortcutOddCount i x := by
    have he : bits i n = bits i x := (take_bits hi).symm.trans
      ((congrArg (List.take i) hit).trans (take_bits hi))
    simpa only [bits_count] using congrArg (fun w : List Bool => w.count true) he
  have gates (i : ℕ) (ip : 0 < i) (hi : i ≤ d) :
      2^i < 3^(shortcutOddCount i n) ∧
        (i ≤ 6 → shortcutOddCount i n = i - if 4 ≤ i then 1 else 0) := by
    rw [odds i hi]
    have h := (pass_iff RowZeroLongCertificate.gM d x).mp hxgood.1 i ip hi
    exact of_decide_eq_true h
  have head : bits 6 n = bits 6 39 := by
    apply RowZeroBallotLeBand.six_of_counts _ (bits_length _ _)
    intro i ip i6
    rw [take_bits i6, bits_count]
    exact (gates i ip (by omega)).2 i6
  have n64 : n%64 = 39 := (parityCode_eq_iff_mod_eq 6 _ ⟨39, by decide⟩ rfl n).mp (code_of_bits head)
  have form : n = 39+64*(n/64) := by omega
  have idxMod : (n/64) ≡ 9*c [MOD 27] := by
    have unscaled : 64*(n/64) ≡ 64*(9*c) [MOD 27] := by
      have h : 39+64*(n/64) ≡ 39+64*(9*c) [MOD 27] := by
        rw [← form, show 64*(9*c)=576*c by ring]
        exact n27
      exact Nat.ModEq.add_left_cancel' 39 h
    exact Nat.ModEq.cancel_left_of_coprime (by decide) unscaled
  have idx : (n/64)%27 = 9*c := by
    change (n/64)%27 = (9*c)%27 at idxMod
    exact idxMod.trans (Nat.mod_eq_of_lt (by omega : 9*c < 27))
  let B := (n+1)/4
  have bp432 : B%432 = 10+144*c := by
    have e := Nat.mod_add_div (n/64) 27
    dsimp [B]
    omega
  have bp144 : B%144=10 := by
    have e := Nat.mod_add_div B 432
    omega
  have physical : 4*B-1=n := by dsimp [B]; omega
  have Dlarge : 64 ≤ D := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
  have lowB : D*8 ≤ B := by dsimp [B]; omega
  have blo : 2^(d+3) ≤ B := by
    rw [pow_add]
    change D*8 ≤ B
    exact lowB
  have bhi : B < 2^(d+3+1) := by
    rw [show d+3+1=d+4 by omega, pow_add]
    change B < D*16
    dsimp [B]
    omega
  have big : 154 ≤ B := by omega
  have pos : 0 < n := by omega
  have pre (i : ℕ) (hi : i ≤ d) : n ≤ shortcutStep^[i] n := by
    rcases Nat.eq_zero_or_pos i with rfl | ip
    · rfl
    have scale := (gates i ip hi).1.le
    have orbit := shortcutSlope_mul_le_shortcutIterate i n
    rw [shortcutSlope_eq_three_pow] at orbit
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right n scale).trans orbit) (by positivity)
  have reserve : 2^6*n ≤ shortcutStep^[d] n := by
    have terminal : 2^(d+6) ≤ 3^(shortcutOddCount d n) := by
      rw [odds d le_rfl]
      exact hxgood.2
    have orbit := shortcutSlope_mul_le_shortcutIterate d n
    rw [shortcutSlope_eq_three_pow] at orbit
    rw [pow_add] at terminal
    have scaled := (Nat.mul_le_mul_right n terminal).trans orbit
    rw [Nat.mul_assoc] at scaled
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  have live : Live n := by
    refine ⟨pos,?_⟩
    intro i hi
    by_cases early : i ≤ d
    · exact pre i early
    obtain ⟨j,rfl⟩ : ∃ j, i = d+j := Nat.exists_eq_add_of_le (by omega)
    have smaller : n < 2^(d+6) := by
      rw [pow_add]
      change n < D*64
      omega
    have log := (Nat.log2_lt pos.ne').mpr smaller
    have hj : j ≤ 6 := by omega
    have tail := FullHorizonShare.halving j (shortcutStep^[d] n)
    have scale := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hj
    have scaled := (Nat.mul_le_mul_right n scale).trans (reserve.trans tail)
    rw [Nat.add_comm, iterate_add_apply]
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  refine ⟨B, ?_, by rwa [physical]⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨blo,bhi⟩,big,bp144,?_⟩,bp432⟩
  rwa [physical]

private theorem shortened_le_column (d c : ℕ) (hd : 6 ≤ d) (hc : c < 3) :
    (shortened d).card ≤ (column (d+3) c).card := by
  classical
  have inj : Set.InjOn (bits d) (↑(shortened d) : Set ℕ) := by
    intro x hx y hy e
    exact RowZeroBallotLeBand.bits_inj_shell
      (mem_filter.mp (show x ∈ shortened d from hx)).1
      (mem_filter.mp (show y ∈ shortened d from hy)).1 e
  rw [← card_image_of_injOn inj]
  have sub : (shortened d).image (bits d) ⊆ (column (d+3) c).image (fun B => bits d (4*B-1)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨B,hB,hbits⟩ := lift_to_column hd hc hx
    exact mem_image.mpr ⟨B,hB,hbits⟩
  exact (card_le_card sub).trans card_image_le

/-- The denominator count is bounded by three times each physical column. -/
theorem ballot_le_column (L c : ℕ) (hL : 3000 < L) (hc : c < 3) :
    M L ≤ 3*(column L c).card := by
  obtain ⟨d,rfl⟩ : ∃ d, L = d+3 := ⟨L-3,by omega⟩
  have identity : M (d+3) = ∑ k ∈ range ((d+1)+1), terminalTally (d+1) (d+1) k := by
    change M ((d+1)+2) = _
    rw [RowZeroLongCertificate.M_eq]
    apply sum_congr rfl
    intro k _
    change (if decide (2^(d+1+5) ≤ 3^k) = true then tally (d+1) k else 0) =
      (if 2^(d+1+5) ≤ 3^k then tally (d+1) k else 0)
    simp only [decide_eq_true_eq]
  have shorter := shortening_bound (d+1) (by omega)
  rw [Nat.add_sub_cancel] at shorter
  rw [identity]
  refine shorter.trans ?_
  rw [shortened_card]
  exact Nat.mul_le_mul_left _ (shortened_le_column d c (by omega) hc)

open TriplingFullHorizonResidual
open private miss_balance from Collatz.Community.Ledger.RowZeroShortEightfold

open scoped Classical in
private theorem band_misses_by_M (L : ℕ) (hL : 3000 < L) :
    200000*((rowZeroBand L).filter (fun B => ¬ Residual4 B)).card ≤ 27001*M L := by
  have lo : 40 ≤ L := by omega
  have ex := miss_balance lo
  have a := RowZeroBallotAllLength.ballot_inequality L hL
  have b := RowZeroLongTail.long_tail L hL
  have bank := RowZeroLinearReserve.bank_reserve lo
  omega
open scoped Classical in
/-- Every first ternary column retains the stated share inside exact Residual4. -/
theorem residual_share (L c : ℕ) (hL : 3000 < L) (hc : c < 3) :
    118997*(column L c).card ≤ 200000*((column L c).filter Residual4).card := by
  have m := ballot_le_column L c hL hc
  have all := band_misses_by_M L hL
  have misses : ((column L c).filter (fun B => ¬ Residual4 B)).card ≤
      ((rowZeroBand L).filter (fun B => ¬ Residual4 B)).card := by
    apply card_le_card
    intro B h
    obtain ⟨hb,hm⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hb).1,hm⟩
  have sum := card_filter_add_card_filter_not (s := column L c) Residual4
  omega

end CollatzConjecture.RowZeroTernaryColumns

#print axioms CollatzConjecture.RowZeroTernaryColumns.ballot_le_column
#print axioms CollatzConjecture.RowZeroTernaryColumns.residual_share
