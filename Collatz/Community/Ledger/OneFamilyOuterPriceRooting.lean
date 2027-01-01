import Collatz.Community.Ledger.OneFamilySparseExactIssuer
import Collatz.Community.Ledger.OneFamilySparseMaximumIssuersCatalogue

namespace CollatzConjecture.OneFamilyOuterPriceRooting
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open OneFamilyChainEndToEnd (V)
open OneFamilySparseMaximumIssuers (C18717 C18808 issuer18717 issuer18808)
open OneFamilySparseMaximumIssuersCatalogue (catalogue)
open private sibling18717 sibling18808 from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers
open private row replay move from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

abbrev Allowance (P : ℕ → Prop) (M : ℕ) : Prop :=
  ∀ c, 0<c → S c → c≤196608*M → Q P c

/-- The sharp physical bound reaches every earlier positive point when M is odd. -/
theorem rooted {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {M : ℕ} (odd : M%2=1) (wallet : Allowance P M) :
    ∀ x, 0<x → x<M → (P x ↔ P 1) := by
  classical
  intro x xp xM
  by_contra bad
  let A (n : ℕ) := P n ↔ P 1
  let F (n : ℕ) := 0<n ∧ ¬A n
  have ex : ∃ n, F n := ⟨x,xp,bad⟩
  let m := Nat.find ex
  obtain ⟨mp,mf⟩ : F m := Nat.find_spec ex
  have prior (y : ℕ) (py : 0<y) (hy : y < m) : A y := by
    by_contra no
    exact Nat.find_min ex hy (show F y from ⟨py,no⟩)
  have mx : m≤x := Nat.find_min' ex (show F x from ⟨xp,bad⟩)
  have ia (n : ℕ) : A n ↔ A (shortcutStep n) := iff_congr (inv n) Iff.rfl
  have oddm : m%2=1 := by
    by_contra no
    have par : Even m := Nat.even_iff.mpr (by omega)
    have eq : shortcutStep m=m/2 := by simp [shortcutStep,par]
    exact mf ((ia m).mpr (eq ▸ prior (m/2) (by omega) (by omega)))
  obtain ⟨r,mem,t,hm,_,pos,sc,_,_,_,cap,no⟩ :=
    OneFamilySparseExactIssuer.request_at_least_failure ia (show A 1 from Iff.rfl) mp mf prior
  have within : parent r t≤196608*M := by omega
  exact no (iff_congr (wallet _ pos sc within) Iff.rfl)

/-- On the original maximum row, the smaller allowance buys the sibling. -/
theorem comparison18717 (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (wallet : Allowance P (113994523+107495424*t))
    (hit : S (22412235390346+21134460321792*t)) :
    Q P (22412235390346+21134460321792*t) ↔ (P (113994523+107495424*t) ↔ P 1) := by
  have prior := rooted inv (M:=113994523+107495424*t) (by omega) wallet
  have loan : Q P (32830422922+30958682112*t) := by
    apply wallet _ (by omega) _ (by omega)
    change S (parent C18717 t)
    apply sparse_of_request sibling18717 (by decide) (by dsimp [parent,C18717]; omega)
    exact issuer18717 catalogue t hit
  have lower : P (22412235390346+21134460321792*t) ↔ P 1 :=
    (move inv ((row 22412235390346 21134460321792 24 324617219 306110016 t (by decide) (by decide +kernel)).trans (row 96182879 90699264 3 324617219 306110016 t (by decide) (by decide +kernel)).symm)).trans (prior (96182879+90699264*t) (by omega) (by omega))
  have CL : P (32830422922+30958682112*t) ↔ P (113994523+107495424*t) := move inv ((row 32830422922 30958682112 10 288548639 272097792 t (by decide) (by decide +kernel)).trans (row 113994523 107495424 5 288548639 272097792 t (by decide) (by decide +kernel)).symm)
  have CU : P (201710118513113+190210142896128*t) ↔ P (295473806297+278628139008*t) := move inv ((row 201710118513113 190210142896128 26 2191166228 2066242608 t (by decide) (by decide +kernel)).trans (row 295473806297 278628139008 15 2191166228 2066242608 t (by decide) (by decide +kernel)).symm)
  change P (32830422922+30958682112*t) ↔ P (9*(32830422922+30958682112*t)-1) at loan
  rw [show 9*(32830422922+30958682112*t)-1=295473806297+278628139008*t by omega] at loan
  change (P (22412235390346+21134460321792*t) ↔ P (9*(22412235390346+21134460321792*t)-1)) ↔ _
  rw [show 9*(22412235390346+21134460321792*t)-1=201710118513113+190210142896128*t by omega]
  have upper := (CU.trans loan.symm).trans CL
  exact ⟨fun h => (upper.symm.trans h.symm).trans lower, fun h => lower.trans (h.symm.trans upper.symm)⟩

/-- On the original maximum row, the smaller allowance buys the sibling. -/
theorem comparison18808 (t : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (wallet : Allowance P (1661904667+1289945088*t))
    (hit : S (326743752981898+253613523861504*t)) :
    Q P (326743752981898+253613523861504*t) ↔ (P (1661904667+1289945088*t) ↔ P 1) := by
  have prior := rooted inv (M:=1661904667+1289945088*t) (by omega) wallet
  have loan : Q P (478628544394+371504185344*t) := by
    apply wallet _ (by omega) _ (by omega)
    change S (parent C18808 t)
    apply sparse_of_request sibling18808 (by decide) (by dsimp [parent,C18808]; omega)
    exact issuer18808 catalogue t hit
  have lower : P (326743752981898+253613523861504*t) ↔ P 1 :=
    (move inv ((row 326743752981898 253613523861504 24 4732533215 3673320192 t (by decide) (by decide +kernel)).trans (row 1402232063 1088391168 3 4732533215 3673320192 t (by decide) (by decide +kernel)).symm)).trans (prior (1402232063+1088391168*t) (by omega) (by omega))
  have CL : P (478628544394+371504185344*t) ↔ P (1661904667+1289945088*t) := move inv ((row 478628544394 371504185344 10 4206696191 3265173504 t (by decide) (by decide +kernel)).trans (row 1661904667 1289945088 5 4206696191 3265173504 t (by decide) (by decide +kernel)).symm)
  have CU : P (2940693776837081+2282521714753536*t) ↔ P (4307656899545+3343537668096*t) := move inv ((row 2940693776837081 2282521714753536 26 31944599201 24794911296 t (by decide) (by decide +kernel)).trans (row 4307656899545 3343537668096 15 31944599201 24794911296 t (by decide) (by decide +kernel)).symm)
  change P (478628544394+371504185344*t) ↔ P (9*(478628544394+371504185344*t)-1) at loan
  rw [show 9*(478628544394+371504185344*t)-1=4307656899545+3343537668096*t by omega] at loan
  change (P (326743752981898+253613523861504*t) ↔ P (9*(326743752981898+253613523861504*t)-1)) ↔ _
  rw [show 9*(326743752981898+253613523861504*t)-1=2940693776837081+2282521714753536*t by omega]
  have upper := (CU.trans loan.symm).trans CL
  exact ⟨fun h => (upper.symm.trans h.symm).trans lower, fun h => lower.trans (h.symm.trans upper.symm)⟩

def Top (M D : ℕ) : Prop :=
  (∃ t, M=113994523+107495424*t ∧ D=22412235390346+21134460321792*t) ∨
  (∃ t, M=1661904667+1289945088*t ∧ D=326743752981898+253613523861504*t)

def First (P : ℕ → Prop) (M : ℕ) : Prop :=
  0<M ∧ ¬(P M ↔ P 1) ∧ ∀ x, 0<x → x<M → (P x ↔ P 1)

/-- The buyer discrepancy recovers leastness, as well as the source label. -/
theorem first_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {M D : ℕ} (top : Top M D) (wallet : Allowance P M) (live : S D) :
    ¬Q P D ↔ First P M := by
  have odd : M%2=1 := by rcases top with ⟨t,rfl,_⟩ | ⟨t,rfl,_⟩ <;> omega
  have pp : 0<M := by omega
  have cmp : Q P D ↔ (P M ↔ P 1) := by
    rcases top with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩
    · exact comparison18717 t inv wallet live
    · exact comparison18808 t inv wallet live
  exact ⟨fun no => ⟨pp,fun atM => no (cmp.mpr atM),rooted inv odd wallet⟩,
    fun h agree => h.2.1 (cmp.mp agree)⟩

/-- The first separating genuine buyer has the entire original Below, including
off-support positive doors, and realizes the same invariant predicate. -/
theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {M D : ℕ} (top : Top M D) (wallet : Allowance P M) (live : S D) (fail : ¬Q P D) :
    First P M ∧ ∃ b, 196608*M<b ∧ b≤D ∧ S b ∧ ¬Q P b ∧ V b=b ∧
      TriplingAgreementBelowWith V P b ∧ ∀ c, 0<c → S c → ¬Q P c → b≤c := by
  classical
  have first := (first_iff inv top wallet live).mp fail
  have price : D<196609*M ∧ 0<D := by
    rcases top with ⟨t,rfl,rfl⟩ | ⟨t,rfl,rfl⟩ <;> omega
  let F (x : ℕ) := 0<x ∧ S x ∧ ¬Q P x
  have ex : ∃ x, F x := ⟨D,price.2,live,fail⟩
  let b := Nat.find ex
  obtain ⟨pb,sb,fb⟩ : F b := Nat.find_spec ex
  have least (c : ℕ) (pc : 0<c) (sc : S c) (fc : ¬Q P c) : b≤c :=
    Nat.find_min' ex (show F c from ⟨pc,sc,fc⟩)
  have bd := least D price.2 live fail
  have high : 196608*M<b := by
    by_contra! no
    exact fb (wallet b pb sb no)
  have vb : V b=b := rank_at_sparse sb
  refine ⟨first,b,high,bd,sb,fb,vb,?_,least⟩
  intro c pc _ cheaper
  rw [vb] at cheaper
  by_cases sc : S c
  · rw [show V c=c from rank_at_sparse sc] at cheaper
    by_contra no
    have := least c pc sc no
    omega
  · have vc : V c=9*196609*c := by unfold V rank; exact ite_eq_right sc
    rw [vc] at cheaper
    exact (first.2.2 c pc (by omega)).trans (first.2.2 (9*c-1) (by omega) (by omega)).symm

#print axioms rooted
#print axioms comparison18717
#print axioms comparison18808
#print axioms first_iff
#print axioms original
end CollatzConjecture.OneFamilyOuterPriceRooting
