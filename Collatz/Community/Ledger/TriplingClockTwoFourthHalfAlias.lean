import Collatz.Community.Ledger.TriplingLowClockFifthsTree

namespace CollatzConjecture.TriplingClockTwoFourthHalfAlias
open TriplingAffineRoute TriplingTowerForkRoute
open TriplingLowClockFifthsTree (rank banned)
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
private def q (s:Form) : Form := (9*s.1-1,9*s.2)
private def eqword (s v : Form) (w:String) := decide (follow (fun _=>false) s (digits w)=some v)
private theorem word {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (k:ℕ) (s v:Form)
    (w:String) (ok:eqword s v w=true) : P (value s k)↔P (value v k) :=
  walk_label hp (fun _ _ _ impossible=>by contradiction) _ _ _ (of_decide_eq_true ok)

private theorem trit_only (s:Form) (k:ℕ)
    (receipt:banned.all (fun c => (c==(4782969,1) || c==(4782969,4782952)) ||
      TriplingIntervalChargedExcept.avoids s c.1 c.2)=true)
    (plus:value s k % 4782969 ≠ 1) (neg:value s k % 4782969 ≠ 4782952) :
    rank (value s k)=value s k := by
  apply ite_eq_left
  intro c hc
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp receipt c hc) with tr|safe
  · rcases Bool.or_eq_true_iff.mp tr with h|h
    · cases (beq_iff_eq.mp h);exact plus
    · cases (beq_iff_eq.mp h);exact neg
  · exact TriplingIntervalChargedExcept.avoids_sound safe k

/-- For every k the two aliases have the exact same comparison as F=1+18k. -/
theorem aliases {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (k:ℕ) :
    ((P (1+18*k)↔P (8+162*k)) ↔ (P (3+64*k)↔P (26+576*k))) ∧
    ((P (1+18*k)↔P (8+162*k)) ↔ (P (6+128*k)↔P (53+1152*k))) := by
  have a:=word hp k (3,64) (1,18) "OOHHH" (by decide)
  have b:=word hp k (26,576) (8,162) "HOHHO" (by decide)
  have c:=word hp k (6,128) (1,18) "HOOHHH" (by decide)
  have d:=word hp k (53,1152) (8,162) "OHHHHO" (by decide)
  dsimp [value] at a b c d
  exact ⟨⟨fun h=>a.trans (h.trans b.symm),fun h=>a.symm.trans (h.trans b)⟩,
    ⟨fun h=>c.trans (h.trans d.symm),fun h=>c.symm.trans (h.trans d)⟩⟩

/-- Both selections are priced at the original clock-two depth-one D=4 parent. -/
theorem funded {P : ℕ→Prop} (hp : ∀n,P n↔P (shortcutStep n)) (k:ℕ)
    (below:TriplingAgreementBelowWith rank P (10+144*k))
    (site : (k%9=7 ∧ (3+64*k)%4782969≠1 ∧ (3+64*k)%4782969≠4782952) ∨
      (k%9=2 ∧ (6+128*k)%4782969≠1 ∧ (6+128*k)%4782969≠4782952)) :
    P (1+18*k)↔P (8+162*k) := by
  have raw (n:ℕ) : n≤rank n := by unfold TriplingLowClockFifthsTree.rank TriplingLowClockListRank.rank;split <;> omega
  rcases site with ⟨ad,pos,neg⟩|⟨ad,pos,neg⟩
  · have cost:=trit_only (3,64) k (by decide +kernel) pos neg
    change rank (3+64*k)=3+64*k at cost
    apply (aliases hp k).1.mpr
    convert below (3+64*k) (by omega) (by omega) (cost.trans_lt ((by omega : 3+64*k<10+144*k).trans_le (raw _))) using 2; omega
  · have cost:=trit_only (6,128) k (by decide +kernel) pos neg
    change rank (6+128*k)=6+128*k at cost
    apply (aliases hp k).2.mpr
    convert below (6+128*k) (by omega) (by omega) (cost.trans_lt ((by omega : 6+128*k<10+144*k).trans_le (raw _))) using 2; omega

#print axioms aliases
#print axioms funded
end CollatzConjecture.TriplingClockTwoFourthHalfAlias
