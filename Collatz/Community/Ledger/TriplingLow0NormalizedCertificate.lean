import Collatz.Community.Ledger.TriplingLow0OddContractingReturn
namespace CollatzConjecture.TriplingLow0NormalizedCertificate
open private physical_paths original_budget from Collatz.Community.Ledger.TriplingLow0OddContractingReturn
open private walk walk_sound from Collatz.Community.Ledger.PhysicalBinaryWindow
open private F atIndex from Collatz.Community.Ledger.DeepTowerBinaryBudget

private theorem edge_of_label {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j N : ℕ) (np : 0 < N)
    (final_label : P (4*(1279+1458*j)-1) ↔ P N)
    (bound : 4*N ≤ 7*(1279+1458*j)+11)
    (earlier : SparseBinaryDiagonal.Earlier P (2021+2304*j)) :
    PhysicalBinaryWindow.Edge P (2021+2304*j) := by
  let u := 2021+2304*j
  let t := 379+432*j
  let c := 1279+1458*j
  let M := max t N
  have cp : 0<c := by dsimp [c]; omega
  change SparseBinaryDiagonal.Earlier P u at earlier
  have ec := earlier c cp (by dsimp [c,u]; omega)
  unfold PhysicalBinaryWindow.Edge at ec
  have middle := inv (8*c-1)
  rw [show shortcutStep (8*c-1)=12*c-1 by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega] at middle
  have upper := inv (81*t-5)
  rw [show shortcutStep (81*t-5)=12*c-1 by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [c,t];omega] at upper
  have chain : P (4*c-1) ↔ P (81*t-5) :=
    ec.trans (middle.trans upper.symm)
  have margin : 8*(M+1)<9*u := original_budget j N bound
  have bank : PhysicalBinaryWindow.Window P 9 (8*(M+1)) :=
    fun q qp cost => earlier q qp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv M bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t];omega) (Nat.le_max_left _ _)).trans
      (paid N np (Nat.le_max_right _ _)).symm
  change P (4*c-1) ↔ P N at final_label
  obtain ⟨lo,hi⟩ := physical_paths j
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (4042+4608*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(4042+4608*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u];omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=4042+4608*j by dsimp [u];omega]
  exact lower_label.trans (common.trans (final_label.symm.trans (chain.trans upper_label.symm)))

private theorem odd_leaf {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (earlier : SparseBinaryDiagonal.Earlier P (4325+4608*h)) :
    PhysicalBinaryWindow.Edge P (4325+4608*h) := by
  have bank : PhysicalBinaryWindow.Window P 1 (4608*h+4324) := by
    intro q qp price
    exact earlier q qp (by omega)
  have old := walk_sound hp "BBj".toList 1
    (4608,4324) (11664,10948) (8748,8211) (by decide +kernel) h bank
  change P (11664*h+10948-1) ↔ P (8748*h+8211-1) at old
  have halve := hp (8210+8748*h)
  rw [show shortcutStep (8210+8748*h)=4105+4374*h by
    rw [TowerJumpIsCollatz.ss_even _ (by omega)];omega] at halve
  have label : P (4*(1279+1458*(1+2*h))-1) ↔ P (4105+4374*h) := by
    rw [show 4*(1279+1458*(1+2*h))-1=11664*h+10948-1 by omega]
    exact old.trans (by simpa [Nat.add_comm] using halve)
  have hu : 2021+2304*(1+2*h)=4325+4608*h := by omega
  have result := edge_of_label hp (1+2*h) (4105+4374*h) (by omega) label
    (by omega) (by simpa only [hu] using earlier)
  simpa only [hu] using result

private theorem eighth_leaf {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (earlier : SparseBinaryDiagonal.Earlier P (20453+36864*h)) :
    PhysicalBinaryWindow.Edge P (20453+36864*h) := by
  have bank : PhysicalBinaryWindow.Window P 1 (36864*h+20452) := by
    intro q qp price
    exact earlier q qp (by omega)
  have old := walk_sound hp "BBABBj".toList 1
    (36864,20452) (93312,51772) (78732,43683) (by decide +kernel) h bank
  change P (93312*h+51772-1) ↔ P (78732*h+43683-1) at old
  have halve := hp (43682+78732*h)
  rw [show shortcutStep (43682+78732*h)=21841+39366*h by
    rw [TowerJumpIsCollatz.ss_even _ (by omega)];omega] at halve
  have label : P (4*(1279+1458*(8+16*h))-1) ↔ P (21841+39366*h) := by
    rw [show 4*(1279+1458*(8+16*h))-1=93312*h+51772-1 by omega]
    exact old.trans (by simpa [Nat.add_comm] using halve)
  have hu : 2021+2304*(8+16*h)=20453+36864*h := by omega
  have result := edge_of_label hp (8+16*h) (21841+39366*h) (by omega) label
    (by omega) (by simpa only [hu] using earlier)
  simpa only [hu] using result

theorem window_of_normalized_returns
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨ (∃ j : ℕ, u = 869 + 2304 * j) ∨
        (∃ h : ℕ, u = 4325 + 4608 * h) ∨
        (∃ h : ℕ, u = 20453 + 36864 * h) ∨
        (∃ j r s v z : ℕ, u = 2021 + 2304 * j ∧ 0 < v ∧ Odd v ∧
          ((1 ≤ r ∧ r + 6 ≤ s ∧
            1280 + 1458 * j = 8 ^ r * v ∧
            9 ^ (r + 1) * v = 11 + 4 ^ s * z) ∨
           (r + 1 ≤ s ∧
            1280 + 1458 * j = 2 * 8 ^ r * v ∧
            9 ^ (r + 1) * v = 7 + 2 * 4 ^ s * z) ∨
           (r + 3 ≤ s ∧
            1280 + 1458 * j = 4 * 8 ^ r * v ∧
            3 * 9 ^ (r + 1) * v = 9 + 2 * 4 ^ s * z))))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n;simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0OddContractingReturn.window_of_odd_contracting_returns hp d cap
    (fun u => covered u ∨ (∃ h : ℕ, u=4325+4608*h) ∨ ∃ h : ℕ, u=20453+36864*h)
  · intro u positive price branch earlier
    rcases branch with old | ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact recover u positive price old earlier
    · exact odd_leaf inv h earlier
    · exact eighth_leaf inv h earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | whole | oddReturn | eighth | guarded
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl whole)
    · exact Or.inl (Or.inr (Or.inl oddReturn))
    · exact Or.inl (Or.inr (Or.inr eighth))
    · exact Or.inr (Or.inr guarded)

#print axioms window_of_normalized_returns
end CollatzConjecture.TriplingLow0NormalizedCertificate
