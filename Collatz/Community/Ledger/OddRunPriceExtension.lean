import Collatz.Community.Ledger.EightStepReplacement

/-!
Price localization on two residue classes with an initial odd run.
There is no assumption about the number of earlier smaller visits.
-/
namespace CollatzConjecture.OddRunPriceExtension
open Function Finset CommonContinuation ExactArrival OptimalEndpoint
open ReciprocalGainTransfer ShiftedSourceWindow EightStepReplacement ParityGainSum
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

def Size (n h : ℕ) : Prop :=
  (2^22 ≤ n ∧ h ≤ 512) ∨ (2^70 ≤ n ∧ h ≤ 34589489004)

def Bound (n h B : ℕ) : Prop :=
  ∀ i ≤ h, (∀ k < i, 1 ≤ gain k n) → price i n ≤ (n:ℝ)+B+1

theorem size {n h r t : ℕ} (hn : 2^22 ≤ n) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : h ≤ r+t+300) (hu : h ≤ 34589489004) : Size n h := by
  by_cases hs : r ≤ 70
  · have ha := (ht.trans (Nat.pow_le_pow_right (by norm_num : 0<3) hs)).trans_lt
      (by norm_num : (3:ℕ)^70 < 2^112)
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1<2)).mp ha
    exact Or.inl ⟨hn,by omega⟩
  · have hl := Nat.le_of_dvd (show 0<n+1 by omega) hd
    have hbig := (Nat.pow_le_pow_right (by norm_num : 0<2) (by omega : 71 ≤ r)).trans hl
    exact Or.inr ⟨by omega,hu⟩

theorem small_block {x s L : ℕ} (hl : L ≤ 8)
    (hg : ∀ i < L, 1 ≤ gain (s+i) x) :
    weight (s+L) x ≤ weight s x + ∑ i ∈ range L, (89/100:ℝ)^i := by
  apply NineteenGains.block x s L 100 89 (by norm_num) (by norm_num) hg
  intro d hd hu k
  rcases EightVisitPacking.adjacent hd (by omega) k with h|h
  · left; omega
  · right; omega

theorem head8 {x s i : ℕ} (hs : s+8 ≤ i) (hg : ∀ a < i, 1 ≤ gain a x) :
    weight (s+8) x ≤ weight s x + 552/100 := by
  apply (small_block (x:=x) (s:=s) (L:=8) le_rfl (fun a ha => hg _ (by omega))).trans
  apply add_le_add le_rfl
  norm_num [sum_range_succ]

theorem cap32 {n h r t : ℕ} (hd : 2^r ∣ n+1) (ht : 2^(r+t+1) ≤ 3^r)
    (hh : h ≤ r+t+199) : Bound n h 32 := by
  intro i hi hg
  have hw : weight i n < 131 := by
    by_cases hl : i ≤ r+t+9
    · exact (OddRunWinner.cost hd ht (by omega) hg).trans (by norm_num)
    have hx := PhaseNineteen.prefix_bound (x:=n) (s:=r+t+9) (b:=10) (h:=i) (by omega) hg
    have ha := OddRunWinner.initial hd ht
    have hb := head8 (s:=r+t) (by omega) hg
    have hc := small_block (s:=r+t+8) (L:=1) (x:=n) (by omega) (fun a ha => hg _ (by omega))
    norm_num at hx hc
    linarith only [ha,hb,hc,hx]
  push_cast
  linarith only [hw,price_sum i n,one_div_pos.mpr (gain_pos i n)]

theorem cap48 {n h r t : ℕ} (hd : 2^r ∣ n+1) (ht : 2^(r+t+1) ≤ 3^r)
    (hh : h ≤ r+t+300) : Bound n h 48 := by
  intro i hi hg
  have hw : weight i n < 195 := by
    by_cases hl : i ≤ r+t+15
    · exact (OddRunWinner.cost hd ht (by omega) hg).trans (by norm_num)
    have hx := PhaseNineteen.prefix_bound (x:=n) (s:=r+t+15) (b:=15) (h:=i) (by omega) hg
    have ha := OddRunWinner.initial hd ht
    have hb := head8 (s:=r+t) (by omega) hg
    have hc : weight (r+t+15) n ≤ weight (r+t+8) n + 507/100 := by
      apply (small_block (s:=r+t+8) (L:=7) (x:=n) (by omega) (fun a ha => hg _ (by omega))).trans
      apply add_le_add le_rfl
      norm_num [sum_range_succ]
    norm_num at hx
    linarith only [ha,hb,hc,hx]
  push_cast
  linarith only [hw,price_sum i n,one_div_pos.mpr (gain_pos i n)]

/-- When the ordinary trajectory stays above its source, the bound
applies to the whole path. A first deficit would allow the arrival at
date zero, which is too early for the price window. -/
theorem no_deficit {n h B : ℕ} (hz : Size n h) (hc : Gap n B) (hb : Bound n h B)
    (hs : ∀ i ≤ h, n ≤ shortcutStep^[i] n) :
    ∀ i ≤ h, 1 ≤ gain i n := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hp := hb i hi (fun k hk => ih k hk (by omega))
    by_contra! hg
    have h0 : gain i n < gain 0 (shortcutStep^[i] n) := by
      simpa [gain, shortcutSlope] using hg
    have hn := hs i hi
    have hu : B ≤ 48 := by unfold Gap at hc; omega
    rcases hz with ⟨hl,hh⟩|⟨hl,hh⟩
    · have he : price i n < n*(1+1/25000:ℝ) := by
        linarith only [hp,show (B:ℝ) ≤ 48 by exact_mod_cast hu,
          show (2:ℝ)^22 ≤ n by exact_mod_cast hl]
      have ht := (ShiftedSourceWindow.short (by omega) hn (by omega) he rfl h0).2.1
      omega
    · have he : price i n < n*(1+LongClockLattice.eps) := by
        unfold LongClockLattice.eps
        linarith only [hp,show (B:ℝ) ≤ 48 by exact_mod_cast hu,
          show (2:ℝ)^70 ≤ n by exact_mod_cast hl]
      have ht := (ShiftedSourceWindow.long (by omega) hn (by omega) he rfl h0).2.1
      omega

def SmallerAt (n h j : ℕ) : Prop :=
  ∃ y k : ℕ, 0 < y ∧ y < n ∧ (k < h ∨ (k ≤ j+8 ∧ j ≤ k+8)) ∧
    shortcutStep^[h] n = shortcutStep^[k] y ∧ gain h n < gain k y

/-- Any improving visitor forces a smaller one, at the same value,
either before the original date or within eight of the visiting date. -/
theorem direct {n h m j B : ℕ} (hz : Size n h) (hc : Gap n B) (hb : Bound n h B)
    (hm : 0 < m) (he : shortcutStep^[h] n = shortcutStep^[j] m)
    (hg : gain h n < gain j m) : SmallerAt n h j := by
  by_cases hs : ∀ i ≤ h, n ≤ shortcutStep^[i] n
  · have hp := hb h le_rfl (fun k hk => no_deficit hz hc hb hs k hk.le)
    rcases hz with ⟨hn,hh⟩|⟨hn,hh⟩
    · obtain ⟨y,k,hy,hl,hk,hj,hv,ht⟩ := transfer (by omega) hc hh hp hm he hg
      exact ⟨y,k,hy,hl,Or.inr ⟨hk,hj⟩,hv,ht⟩
    · obtain ⟨y,k,hy,hl,hk,hj,hv,ht⟩ := transfer_long (by omega) hc hh hp hm he hg
      exact ⟨y,k,hy,hl,Or.inr ⟨hk,hj⟩,hv,ht⟩
  · push Not at hs
    obtain ⟨i,hi,hd⟩ := hs
    have hn : 0 < n := by omega
    have hu : 0 < i := by
      by_contra! ht
      rw [show i=0 by omega] at hd
      simp at hd
    obtain ⟨hp,hv,ht⟩ := NearNeighborDescent.shorten hn hi hd le_rfl
    exact ⟨_,_,hp,hd,Or.inl (by omega),hv.symm,ht⟩

theorem localize {n m h j B : ℕ} (hz : Size n h) (hc : Gap n B) (hb : Bound n h B)
    (he : shortcutStep^[h] n = shortcutStep^[j] m) (hw : Wins m j) :
    m < n ∨ (m=n ∧ j=h) := by
  rcases lt_or_ge m n with hl|hl
  · exact Or.inl hl
  rcases hz with ⟨hn,hh⟩|⟨hn,hh⟩
  · have hs : (5*(h:ℝ)+1)*(1+1/25000) < 6*(4*n+1)*(1/25000:ℝ) := by
      linarith only [show (2:ℝ)^22 ≤ n by exact_mod_cast hn,
        show (h:ℝ) ≤ 512 by exact_mod_cast hh]
    have h1 := (necessary (by omega) hl he hw (by norm_num) hs (short_gap n h (by omega))).1
    exact EightStepReplacement.minimum (by omega) hc hh (hb h le_rfl (fun i hi => h1 i hi.le)) he hw
  · have hs : (5*(h:ℝ)+1)*(1+LongClockLattice.eps) < 6*(4*n+1)*LongClockLattice.eps := by
      unfold LongClockLattice.eps
      linarith only [show (2:ℝ)^70 ≤ n by exact_mod_cast hn,
        show (h:ℝ) ≤ 34589489004 by exact_mod_cast hh]
    have h1 := (necessary (by omega) hl he hw LongClockLattice.eps_pos hs
      (long_gap n h (by unfold LongClockLattice.width; omega))).1
    exact minimum_long (by omega) hc hh (hb h le_rfl (fun i hi => h1 i hi.le)) he hw

theorem endpoint {n h B : ℕ} (hz : Size n h) (hc : Gap n B) (hb : Bound n h B) :
    Wins n h ↔ SmallerTest n h :=
  OptimalEndpoint.reduce (by unfold Size at hz; omega) (fun _ _ => localize hz hc hb)

/-- Uniform over all run lengths. For a maximal admissible choice of t,
the horizon is floor(r log₂ 3) + 198. -/
theorem band32 {n h r t : ℕ} (hn : 2^22 ≤ n) (hr : 7 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : h ≤ r+t+199) (hu : h ≤ 34589489004)
    (hv : n%9=1 ∨ n%9=3 ∨ n%9=7) :
    (Wins n h ↔ SmallerTest n h) ∧
    ∀ m j : ℕ, 0 < m → shortcutStep^[h] n = shortcutStep^[j] m →
      gain h n < gain j m → SmallerAt n h j := by
  have hz := size hn hd ht (by omega : h ≤ r+t+300) hu
  have hc : Gap n 32 := ⟨OddRunWinner.residue hr hd,Or.inr (Or.inl ⟨rfl,hv⟩)⟩
  have hb := cap32 hd ht hh
  exact ⟨endpoint hz hc hb,fun _ _ => direct hz hc hb⟩

/-- The mod-nine branch with two inverse improvements admits
floor(r log₂ 3) + 299 steps before the common clock limit. -/
theorem band48 {n h r t : ℕ} (hn : 2^22 ≤ n) (hr : 8 ≤ r) (hd : 2^r ∣ n+1)
    (ht : 2^(r+t+1) ≤ 3^r) (hh : h ≤ r+t+300) (hu : h ≤ 34589489004)
    (hv : n%9=3) :
    (Wins n h ↔ SmallerTest n h) ∧
    ∀ m j : ℕ, 0 < m → shortcutStep^[h] n = shortcutStep^[j] m →
      gain h n < gain j m → SmallerAt n h j := by
  have hz := size hn hd ht hh hu
  have hd' : 256 ∣ n+1 := dvd_trans (pow_dvd_pow 2 hr) hd
  have hc : Gap n 48 := ⟨by omega,Or.inr (Or.inr ⟨rfl,by omega,hv⟩)⟩
  have hb := cap48 hd ht hh
  exact ⟨endpoint hz hc hb,fun _ _ => direct hz hc hb⟩

#print axioms band32
#print axioms band48
#print axioms cap32
#print axioms cap48
#print axioms no_deficit
#print axioms direct
#print axioms localize
#print axioms endpoint
end
end CollatzConjecture.OddRunPriceExtension
