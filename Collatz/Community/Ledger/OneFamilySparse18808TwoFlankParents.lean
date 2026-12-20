import Collatz.Community.Ledger.OneFamilySparseWeightThreeFlanks

namespace CollatzConjecture.OneFamilySparse18808TwoFlankParents
open Function OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open OneFamilySparseWeightThreeFlanks (selected)
open private move row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private price from Collatz.Community.Ledger.OneFamilySparseMaximumIssuers

private theorem original_port (t F h : ℕ) (hf : 2<F) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*t))
    (upper : shortcutStep^[h] (9*(326743752981898+253613523861504*t)-1)=F-1)
    (pay : P (selected F) ↔ P 1) : Q P (326743752981898+253613523861504*t) := by
  have low : P (326743752981898+253613523861504*t) ↔ P 1 :=
    (move inv ((row 326743752981898 253613523861504 24 4732533215 3673320192 t (by decide) (by decide +kernel)).trans
      (row 1402232063 1088391168 3 4732533215 3673320192 t (by decide) (by decide +kernel)).symm)).trans
      (price inv below (by omega) (by omega))
  have raw := move inv (k:=0) upper
  exact low.trans ((raw.trans (OneFamilySparseWeightThreeFlanks.label F hf inv)).trans pay).symm

private theorem case1461 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(1461+8192*j))) :
    Q P (326743752981898+253613523861504*(1461+8192*j)) := by
  apply original_port (1461+8192*j) (2722368746882+15251194969974*j) 44 (by omega) inv below
  · rw [show 9*(326743752981898+253613523861504*(1461+8192*j))-1=(3337704919031753177+18698417887260966912*j) by omega,
        show (2722368746882+15251194969974*j)-1=(2722368746881+15251194969974*j) by omega]
    exact row 3337704919031753177 18698417887260966912 44 2722368746881 15251194969974 j (by decide) (by decide +kernel)
  · have paid0 : P (1361184373440+7625597484987*j) ↔ P 1 :=
      (move inv ((row 1361184373440 7625597484987 0 1361184373440 7625597484987 j (by decide) (by decide +kernel)).trans
        (row 1361184373440 7625597484987 0 1361184373440 7625597484987 j (by decide) (by decide +kernel)).symm)).trans
        (price inv below (by omega) (by omega))
    have paid1 : P (5444737493763+30502389939948*j) ↔ P 1 :=
      (move inv ((row 5444737493763 30502389939948 1 8167106240645 45753584909922 j (by decide) (by decide +kernel)).trans
        (row 1790484444575 10030613004288 20 8167106240645 45753584909922 j (by decide) (by decide +kernel)).symm)).trans
        (price inv below (by omega) (by omega))
    rw [selected,if_neg (show (2722368746882+15251194969974*j)%2≠1 by omega)]
    split
    · rw [show 2*(2722368746882+15251194969974*j)-1=(5444737493763+30502389939948*j) by omega]
      exact paid1
    · rw [show (2722368746882+15251194969974*j)/2-1=(1361184373440+7625597484987*j) by omega]
      exact paid0

private theorem case5557 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(5557+8192*j))) :
    Q P (326743752981898+253613523861504*(5557+8192*j)) := by
  apply original_port (5557+8192*j) (10347966231869+15251194969974*j) 44 (by omega) inv below
  · rw [show 9*(326743752981898+253613523861504*(5557+8192*j))-1=(12686913862662236633+18698417887260966912*j) by omega,
        show (10347966231869+15251194969974*j)-1=(10347966231868+15251194969974*j) by omega]
    exact row 12686913862662236633 18698417887260966912 44 10347966231868 15251194969974 j (by decide) (by decide +kernel)
  · have paid0 : P (5173983115934+7625597484987*j) ↔ P 1 :=
      (move inv ((row 5173983115934 7625597484987 0 5173983115934 7625597484987 j (by decide) (by decide +kernel)).trans
        (row 5173983115934 7625597484987 0 5173983115934 7625597484987 j (by decide) (by decide +kernel)).symm)).trans
        (price inv below (by omega) (by omega))
    rw [selected,if_pos (show (10347966231869+15251194969974*j)%2=1 by omega),
        show ((10347966231869+15251194969974*j)-1)/2=(5173983115934+7625597484987*j) by omega]
    exact paid0

/-- Complete original cofactor progression at its published price. -/
theorem original1461 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(1461+4096*j))) :
    Q P (326743752981898+253613523861504*(1461+4096*j)) := by
  by_cases even : j%2=0
  · rw [show 1461+4096*j=1461+8192*(j/2) by omega] at below ⊢
    exact case1461 (j/2) inv below
  · rw [show 1461+4096*j=5557+8192*(j/2) by omega] at below ⊢
    exact case5557 (j/2) inv below
#print axioms original1461

private theorem case3615 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(3615+8192*j))) :
    Q P (326743752981898+253613523861504*(3615+8192*j)) := by
  apply original_port (3615+8192*j) (6732509611790+15251194969974*j) 44 (by omega) inv below
  · rw [show 9*(326743752981898+253613523861504*(3615+8192*j))-1=(8254256692610869721+18698417887260966912*j) by omega,
        show (6732509611790+15251194969974*j)-1=(6732509611789+15251194969974*j) by omega]
    exact row 8254256692610869721 18698417887260966912 44 6732509611789 15251194969974 j (by decide) (by decide +kernel)
  · have paid0 : P (3366254805894+7625597484987*j) ↔ P 1 :=
      (move inv ((row 3366254805894 7625597484987 0 3366254805894 7625597484987 j (by decide) (by decide +kernel)).trans
        (row 3366254805894 7625597484987 0 3366254805894 7625597484987 j (by decide) (by decide +kernel)).symm)).trans
        (price inv below (by omega) (by omega))
    have paid1 : P (13465019223579+30502389939948*j) ↔ P 1 :=
      (move inv ((row 13465019223579 30502389939948 1 20197528835369 45753584909922 j (by decide) (by decide +kernel)).trans
        (row 4427928342431 10030613004288 20 20197528835369 45753584909922 j (by decide) (by decide +kernel)).symm)).trans
        (price inv below (by omega) (by omega))
    rw [selected,if_neg (show (6732509611790+15251194969974*j)%2≠1 by omega)]
    split
    · rw [show 2*(6732509611790+15251194969974*j)-1=(13465019223579+30502389939948*j) by omega]
      exact paid1
    · rw [show (6732509611790+15251194969974*j)/2-1=(3366254805894+7625597484987*j) by omega]
      exact paid0

private theorem case7711 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(7711+8192*j))) :
    Q P (326743752981898+253613523861504*(7711+8192*j)) := by
  apply original_port (7711+8192*j) (14358107096777+15251194969974*j) 44 (by omega) inv below
  · rw [show 9*(326743752981898+253613523861504*(7711+8192*j))-1=(17603465636241353177+18698417887260966912*j) by omega,
        show (14358107096777+15251194969974*j)-1=(14358107096776+15251194969974*j) by omega]
    exact row 17603465636241353177 18698417887260966912 44 14358107096776 15251194969974 j (by decide) (by decide +kernel)
  · have paid0 : P (7179053548388+7625597484987*j) ↔ P 1 :=
      (move inv ((row 7179053548388 7625597484987 0 7179053548388 7625597484987 j (by decide) (by decide +kernel)).trans
        (row 7179053548388 7625597484987 0 7179053548388 7625597484987 j (by decide) (by decide +kernel)).symm)).trans
        (price inv below (by omega) (by omega))
    rw [selected,if_pos (show (14358107096777+15251194969974*j)%2=1 by omega),
        show ((14358107096777+15251194969974*j)-1)/2=(7179053548388+7625597484987*j) by omega]
    exact paid0

/-- Complete original cofactor progression at its published price. -/
theorem original3615 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(3615+4096*j))) :
    Q P (326743752981898+253613523861504*(3615+4096*j)) := by
  by_cases even : j%2=0
  · rw [show 3615+4096*j=3615+8192*(j/2) by omega] at below ⊢
    exact case3615 (j/2) inv below
  · rw [show 3615+4096*j=7711+8192*(j/2) by omega] at below ⊢
    exact case7711 (j/2) inv below
#print axioms original3615
end CollatzConjecture.OneFamilySparse18808TwoFlankParents
