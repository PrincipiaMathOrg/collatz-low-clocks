import Collatz.Community.Ledger.Row314MiddleFootprints

namespace CollatzConjecture.Row314H2Port
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314MiddleRaise (price weight)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open private Legal replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 2048

abbrev source (k : ℕ) := 232498+294912*k
abbrev helper (k : ℕ) := 1859986+2359296*k

theorem reaches_helper {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (inner : Q P (helper k)) : Q P (source k) := by
  apply replay inv (f:=⟨232498,294912⟩) (clock:=15)
    (gs:=[⟨⟨1859986,2359296⟩,18,false⟩]) (by decide +kernel) k
  simpa [value,helper] using inner

theorem nonfloor_price {E : ℕ → Prop} (k : ℕ)
    (nf : ¬ Row314StratifiedPrice.Floor LowDonors (source k)) : 2^34 ≤ price E (source k) := by
  apply le_trans _ (Row314MiddleRaise.old_le E (source k))
  have five : source k%2304=2098 := by unfold source; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (source k) := by unfold source Row314OwnThreeFourFive.Raised; omega
  rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  simp only [Row314StratifiedPrice.price,ite_eq_left (show source k%2304=2098 ∧ _ from ⟨five,nr⟩),ite_eq_right nf]
  split_ifs <;> decide +kernel

/-- Replaying the interior book below the original source also pays an expensive intermediate helper. -/
theorem substitute {P E : ℕ → Prop} {L k : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {clock u : ℕ} {gs : List Gate} (book : Row314CheapOne.Book f clock gs)
    (pos : helper k=value f u)
    (low : ∀ g∈gs, Row314StratifiedPrice.Floor LowDonors (value g.form u))
    (budget : Row314FootRank.low * helper k ≤ price E (source k) * source k)
    (below : TriplingAgreementBelowWith (weight E L) P (source k)) : Q P (source k) := by
  have live : Live (source k) :=
    ThreeRow224Price.live_of_cheap (safe_at (f:=⟨232498,294912⟩) (by decide +kernel) k).1 (Or.inr (by unfold source; omega))
  apply reaches_helper inv k
  rw [pos]
  apply replay inv book.2.1 u
  intro g hg
  obtain ⟨safe,five,flat,plain,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp book.2.2 g hg)
  have gr := mod_val g.form u _ _ five flat
  have row : value g.form u%288=82 := by omega
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe u).1 (Or.inr row)
  have floor := low g hg
  have keep := (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl floor)
  have fee : price E (value g.form u)=1 := by
    rw [Row314MiddleRaise.at_floor floor,Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade gr (low_at plain u) keep floor
  have size : value g.form u < Row314FootRank.low * value f u := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right u slope)
  apply below _ (by omega) (by omega)
  rw [weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 gl row,
    ThreeRow314Price.at_open314 live (by unfold source; omega),fee,Nat.one_mul]
  exact size.trans_le (pos ▸ budget)

private abbrev innerGates : List Gate := [
  ⟨⟨28841586789682,19791209299968⟩,41,false⟩,
  ⟨⟨61598193661234,42268920643584⟩,31,false⟩,
  ⟨⟨1752126397475122,1202315964973056⟩,39,true⟩]

/-- A complete arithmetic family whose three terminal helpers are protected by the
same registered interior book. -/
theorem interior_family {P E : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) (nf : ¬Row314StratifiedPrice.Floor LowDonors (source (3624263+387420489*z)))
    (below : TriplingAgreementBelowWith (weight E L) P (source (3624263+387420489*z))) :
    Q P (source (3624263+387420489*z)) := by
  apply substitute inv (f:=⟨446091922,306110016⟩) (clock:=6) (gs:=innerGates)
    (u:=27932+2985984*z) (by decide +kernel)
    (by change 1859986+2359296*(3624263+387420489*z)=446091922+306110016*(27932+2985984*z); omega) _ _ below
  · intro g hg
    simp only [innerGates,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl
    · apply Or.inl
      apply Or.inr
      apply Or.inl
      let rs := Row314JointInterior.b41472_23218
      refine ⟨rs,.b41472_23218Path,rs[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (28841586789682+19791209299968*(27932+2985984*z))%28179280429056=43955576704306%28179280429056
      omega
    · apply Or.inl
      apply Or.inr
      apply Or.inl
      let rs := Row314JointInterior.b41472_23218
      refine ⟨rs,.b41472_23218Path,rs[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (61598193661234+42268920643584*(27932+2985984*z))%60183678025728=93877779543346%60183678025728
      omega
    · apply Or.inl
      apply Or.inr
      apply Or.inl
      let rs := Row314JointInterior.b41472_23218
      refine ⟨rs,.b41472_23218Path,rs[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
      change (1752126397475122+1202315964973056*(27932+2985984*z))%1711891286065152=2670301284788530%1711891286065152
      omega
  · apply le_trans _ (Nat.mul_le_mul_right _ (nonfloor_price (E:=E) _ nf))
    unfold Row314FootRank.low helper source
    omega

/-- Any checked cheap book may supply the intermediate helper. Its ticket prices are
tested at the physical terminal inputs, regardless of the helper's own price. -/
def Booked (k : ℕ) : Prop :=
  ∃ (f : Form) (j u : ℕ) (gs : List Gate), Row314CheapOne.Book f j gs ∧
    helper k=value f u ∧ ∀ g∈gs, Row314StratifiedPrice.Floor LowDonors (value g.form u)

def Replayed (h : ℕ) : Prop :=
  ∃ k, h=807+1024*k ∧ ¬Row314StratifiedPrice.Floor LowDonors (source k) ∧ Booked k

theorem pay_replayed {P E : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Replayed h) : Row314TariffBottom.Goal (weight E L) P h := by
  obtain ⟨k,rfl,nf,f,j,u,gs,bk,eq,low⟩ := hit
  have parent : Row314TariffBottom.parent (807+1024*k)=source k := by
    unfold Row314TariffBottom.parent source; omega
  unfold Row314TariffBottom.Goal
  rw [parent]
  apply substitute inv bk eq low
  apply le_trans _ (Nat.mul_le_mul_right _ (nonfloor_price (E:=E) _ nf))
  unfold Row314FootRank.low helper source
  omega

/-- This reduction specializes to any successor which uses the same tariff formula,
including the buyer-dependent permitted promotions. -/
theorem sparse_iff_unreplayed {P E F K Extra : ℕ → Prop} {L : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Sparse (weight E L) F K Extra P ↔
    Row314TariffBottom.Sparse (weight E L) F K (fun h => Extra h ∨ Replayed h) P := by
  constructor
  · intro original h tight special six paid rest
    exact original h tight special six paid (fun old => rest (Or.inl old))
  · intro smaller h tight special six paid old
    by_cases hit : Replayed h
    · exact pay_replayed inv hit
    · exact smaller h tight special six paid (fun combined => combined.elim old hit)

#print axioms sparse_iff_unreplayed
#print axioms substitute
#print axioms interior_family
end CollatzConjecture.Row314H2Port

