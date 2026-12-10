import Collatz.Community.Ledger.TriplingTierSuccessorRank
import Collatz.Community.Ledger.TriplingClockTwoNineVerified
import Collatz.Community.Ledger.TriplingRelCover325
import Collatz.Community.Ledger.TriplingProfile214Seven
import Collatz.Community.Ledger.TriplingProfile213No225
import Collatz.Community.Ledger.TriplingProfile313No225
import Collatz.Community.Ledger.TriplingProfile235From4

namespace CollatzConjecture.TriplingNineStackedFour
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

abbrev Free := TriplingChargedClassRank.Free TriplingClockTwoNine.marks
def tier (n : ℕ) : ℕ :=
  if n%144=10 then 5 else if n%144=46 then 4 else if n%288=118 then 3 else if n%576=568 then 2 else if n%576=460 then 1 else 0
def weight : ℕ → ℕ
  | 5 => 24583*2308*3073*3641^2
  | 4 => 2308*3073*3641^2
  | 3 => 3073*3641^2
  | 2 => 3641^2
  | 1 => 3641
  | _ => 1

def rank (n : ℕ) : ℕ := if Free n then weight (tier n)*n else weight 5*(152*n)
abbrev Bottom (n : ℕ) := n%288=244 ∨ n%288=28 ∨ n%144=91 ∨ n%288=82
private theorem free_mod (n : ℕ) : Free (n%576) ↔ Free n := by
  have divs : TriplingClockTwoNine.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide
  constructor
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
private theorem tier_mod (n : ℕ) : tier (n%576)=tier n := by
  simp only [tier,Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576),Nat.mod_mod]
private theorem rank_cap (n : ℕ) : weight (tier n) ≤ weight 5 := by
  have finite : ∀ i : Fin 576, weight (tier i.val) ≤ weight 5 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem bottom_left (n : ℕ) : Free n → n%9=1 → tier n=0 → Bottom n := by
  have finite : ∀ i : Fin 576, Free i.val → i.val%9=1 → tier i.val=0 → Bottom i.val := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem bottom_data (n : ℕ) : Bottom n → Free n ∧ n%9=1 ∧ tier n=0 := by
  have finite : ∀ i : Fin 576, Bottom i.val → Free i.val ∧ i.val%9=1 ∧ tier i.val=0 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem target5 (n : ℕ) : n%144=10 → Free n ∧ n%9=1 ∧ tier n=5 := by
  have finite : ∀ i : Fin 576, i.val%144=10 → Free i.val ∧ i.val%9=1 ∧ tier i.val=5 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem helper5 (n : ℕ) : TriplingProfile214Seven.inS n=true → Free n ∧ n%9=1 ∧ weight (tier n)≤weight 4 := by
  have finite : ∀ i : Fin 576, TriplingProfile214Seven.inS i.val=true → Free i.val ∧ i.val%9=1 ∧ weight (tier i.val)≤weight 4 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem target4 (n : ℕ) : n%144=46 → Free n ∧ n%9=1 ∧ tier n=4 := by
  have finite : ∀ i : Fin 576, i.val%144=46 → Free i.val ∧ i.val%9=1 ∧ tier i.val=4 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem helper4 (n : ℕ) : TriplingProfile213No225.inS n=true → Free n ∧ n%9=1 ∧ weight (tier n)≤weight 3 := by
  have finite : ∀ i : Fin 576, TriplingProfile213No225.inS i.val=true → Free i.val ∧ i.val%9=1 ∧ weight (tier i.val)≤weight 3 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem target3 (n : ℕ) : n%288=118 → Free n ∧ n%9=1 ∧ tier n=3 := by
  have finite : ∀ i : Fin 576, i.val%288=118 → Free i.val ∧ i.val%9=1 ∧ tier i.val=3 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem helper3 (n : ℕ) : TriplingProfile313No225.inS n=true → Free n ∧ n%9=1 ∧ weight (tier n)≤weight 2 := by
  have finite : ∀ i : Fin 576, TriplingProfile313No225.inS i.val=true → Free i.val ∧ i.val%9=1 ∧ weight (tier i.val)≤weight 2 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem target2 (n : ℕ) : n%576=568 → Free n ∧ n%9=1 ∧ tier n=2 := by
  have finite : ∀ i : Fin 576, i.val%576=568 → Free i.val ∧ i.val%9=1 ∧ tier i.val=2 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem helper2 (n : ℕ) : TriplingProfile235From4.inS n=true → Free n ∧ n%9=1 ∧ weight (tier n)≤weight 1 := by
  have finite : ∀ i : Fin 576, TriplingProfile235From4.inS i.val=true → Free i.val ∧ i.val%9=1 ∧ weight (tier i.val)≤weight 1 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
private theorem target1 (n : ℕ) : n%576=460 → Free n ∧ n%9=1 ∧ tier n=1 := by
  have finite : ∀ i : Fin 576, i.val%576=460 → Free i.val ∧ i.val%9=1 ∧ tier i.val=1 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod, TriplingProfile214Seven.inS_mod, TriplingProfile213No225.inS_mod, TriplingProfile313No225.inS_mod, TriplingProfile235From4.inS_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩
open private finiteUpper_phase_forced finiteUpper_mod_of_shape from Collatz.Ledger.TriplingFiniteUpperComplement

private theorem stacked_phase_comparison {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {c d D g a b : ℕ}
    (depth : d ≤ 39) (base : c = 2 ^ d * a)
    (oddA : a % 2 = 1) (oddB : b % 2 = 1) (halvings : 2 ≤ g)
    (phase : D = d + 2 ∨ D = d + 3) (shape : 3 ^ D * a = 1 + 2 ^ g * b) :
    (P c ↔ P (9 * c - 1)) ↔ (P a ↔ P b) := by
  have selected : triplingFiniteUpperPhase d a = D :=
    finiteUpper_phase_forced phase (finiteUpper_mod_of_shape halvings shape)
  exact triplingFiniteUpper_comparison hp
    ⟨depth, base, Nat.odd_iff.mpr oddA, halvings, Nat.odd_iff.mpr oddB,
      by simpa only [selected] using shape⟩

private theorem row325 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ} (hc : c % 576 = 460)
    (bottom : ∀ b, 0 < b → (b % 288 = 244 ∨ b % 144 = 91 ∨ b % 288 = 82) →
      b < 3641 * c → (P b ↔ P (9 * b - 1)))
    (own : ∀ b, 0 < b → b % 576 = 460 → b < c → (P b ↔ P (9 * b - 1))) :
    P c ↔ P (9 * c - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, c = 460 + 576 * k := ⟨c / 576, by omega⟩
  subst c
  let u := 115 + 144 * k
  let v := 3493 + 4374 * k
  have hbase : 4 * u = 460 + 576 * k := by dsimp [u]; omega
  have hu : u % 2 = 1 := by dsimp [u]; omega
  have hv : v % 2 = 1 := by dsimp [v]; omega
  have hu9 : 4 * u % 9 = 1 := by dsimp [u]; omega
  have huv : 3 ^ 5 * u = 1 + 2 ^ 3 * v := by
    dsimp [u, v]
    norm_num <;> omega
  have hchange : (P (460 + 576 * k) ↔ P (9 * (460 + 576 * k) - 1)) ↔
      (P u ↔ P v) :=
    stacked_phase_comparison hp (d := 2) (D := 5) (g := 3) (by decide)
      (by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hbase.symm)
      hu hv (by decide) (by decide) huv
  apply hchange.mpr
  refine TriplingRelCover325.comparison_of_rows P hp u v hu hv hu9 huv ?_ ?_ ?_ ?_
  · intro b a v pb rb lt base oddA shape oddB
    apply (stacked_phase_comparison hp (d := 2) (D := 4) (g := 2)
      (by decide) base oddA oddB (by decide) (by decide) shape).mp
    exact bottom b pb (Or.inl rb) (by simpa only [hbase] using lt)
  · intro b a v pb rb lt base oddA shape oddB
    apply (stacked_phase_comparison hp (d := 0) (D := 3) (g := 3)
      (by decide) base oddA oddB (by decide) (by decide) shape).mp
    exact bottom b pb (Or.inr (Or.inl rb)) (by simpa only [hbase] using lt)
  · intro b a v pb rb lt base oddA shape oddB
    apply (stacked_phase_comparison hp (d := 1) (D := 4) (g := 3)
      (by decide) base oddA oddB (by decide) (by decide) shape).mp
    exact bottom b pb (Or.inr (Or.inr rb)) (by simpa only [hbase] using lt)
  · intro b a v pb rb lt base oddA shape oddB
    apply (stacked_phase_comparison hp (d := 2) (D := 5) (g := 3)
      (by decide) base oddA oddB (by decide) (by decide) shape).mp
    exact own b pb rb (by simpa only [hbase] using lt)

private theorem lower_lt {c b t u K : ℕ} (fc : Free c) (fb : Free b)
    (tc : weight (tier c) ≤ weight u) (tb : tier b=t)
    (eqw : weight u*K=weight t) (pos : 0<weight u) (bound : c<K*b) :
    rank c < rank b := by
  simp only [rank,if_pos fc,if_pos fb,tb]
  calc weight (tier c)*c ≤ weight u*c := Nat.mul_le_mul_right _ tc
       _ < weight u*(K*b) := Nat.mul_lt_mul_of_pos_left bound pos
       _ = weight t*b := by rw [← Nat.mul_assoc,eqw]

theorem agreement_of {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (cb : ∀ b, 0<b → b%9=1 → Free b → Bottom b → TriplingAgreementBelowWith rank P b →
      (P b ↔ P (9*b-1))) {n : ℕ} (pn : 0<n) (an : n%9=1) : P n ↔ P (9*n-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V := rank) ?_ pn an
  intro b pb ab below
  by_cases fb : Free b
  · by_cases h5 : b%144=10
    · have tb := (target5 b h5).2.2
      have shape : 10+144*(b/144)=b := by omega
      have step := TriplingProfile214Seven.local_step (P := P) hp (b/144)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper5 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 4*24583=weight 5) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target5 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h4 : b%144=46
    · have tb := (target4 b h4).2.2
      have shape : 46+144*(b/144)=b := by omega
      have step := TriplingProfile213No225.local_step (P := P) hp (b/144)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper4 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 3*2308=weight 4) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target4 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h3 : b%288=118
    · have tb := (target3 b h3).2.2
      have shape : 118+288*(b/288)=b := by omega
      have step := TriplingProfile313No225.local_step (P := P) hp (b/288)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper3 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 2*3073=weight 3) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target3 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h2 : b%576=568
    · have tb := (target2 b h2).2.2
      have shape : 568+576*(b/576)=b := by omega
      have step := TriplingProfile235From4.local_step (P := P) hp (b/576)
      rw [shape] at step
      apply step
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := helper2 c hc
        exact below c pc ac (lower_lt fc fb tc tb (by decide : weight 1*3641=weight 2) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target2 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)
    by_cases h1 : b%576=460
    · have tb := (target1 b h1).2.2
      apply row325 hp h1
      · intro c pc hc bound
        have bot : Bottom c := by unfold Bottom; rcases hc with h|h|h <;> tauto
        obtain ⟨fc,ac,tc⟩ := bottom_data c bot
        exact below c pc ac (lower_lt fc fb (by rw [tc] : weight (tier c)≤weight 0) tb
          (by decide : weight 0*3641=weight 1) (by decide) bound)
      · intro c pc hc bound
        obtain ⟨fc,ac,tc⟩ := target1 c hc
        apply below c pc ac
        simp only [rank,if_pos fc,if_pos fb,tc,tb]
        exact Nat.mul_lt_mul_of_pos_left bound (by decide)

    exact cb b pb ab fb (bottom_left b fb ab (by simp [tier,h5,h4,h3,h2,h1])) below
  · apply TriplingClockTwoNineVerified.charged_original hp pb fb
    intro c pc ac lt
    apply below c pc ac
    have cap : rank c ≤ weight 5 * TriplingChargedClassRank.rank TriplingClockTwoNine.marks c := by
      by_cases fc : Free c
      · simp only [rank,if_pos fc,TriplingChargedClassRank.rank_free fc]
        exact Nat.mul_le_mul_right c (rank_cap c)
      · simp only [rank,if_neg fc,TriplingChargedClassRank.rank_charged fc,Nat.le_refl]
    calc rank c ≤ _ := cap
         _ < weight 5 * TriplingChargedClassRank.rank TriplingClockTwoNine.marks b :=
           Nat.mul_lt_mul_of_pos_left lt (by decide)
         _ = rank b := by simp only [rank,if_neg fb,TriplingChargedClassRank.rank_charged fb]

/-- The four bottom callbacks, each at the displayed stacked rank, imply Collatz. -/
theorem collatz_of (cb : ∀ b, 0<b → b%9=1 → Free b → Bottom b →
    TriplingAgreementBelowWith rank ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling (fun _ hb hb9 _ _ => agreement_of hp cb hb hb9) n pos

#print axioms collatz_of
end CollatzConjecture.TriplingNineStackedFour
