import Collatz.Community.Ledger.WalletLeastCommonTariff
namespace CollatzConjecture.WalletConvergentOwners
open Row314CommonRank (Guard Paid parent)
open OriginalPaidRayResidual (Merged)
open Row314TariffBottom (Protected)
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

def One (n : ℕ) : Prop := ∃ j : ℕ,shortcutStep^[j] n=1
def Basin (b : ℕ) : Prop := One b ∧ One (9*b-1)
def Valid (h : ℕ) : Prop := Guard h ∧ h%8=7 ∧ h%32768≠20871 ∧ ¬Merged (parent h) ∧ Basin (parent h)
def Admits (L s : ℕ) (D : ℕ → Prop) : Prop := ∃ f, Protected s f ∧ (∀ b,0<f b) ∧
  ∀ h,D h → ¬Paid (Row314TariffBottom.weight s f L) h

theorem meet {a b : ℕ} (ha : One a) (hb : One b) : Row314SmallerTransfers.Meets a b :=by
  obtain ⟨i,ia⟩:=ha
  obtain ⟨j,jb⟩:=hb
  exact ⟨i,j,ia.trans jb.symm⟩

theorem compare {W : ℕ → ℕ} {h d : ℕ} (unpaid : ¬Paid W h) (own : Basin (parent h))
    (dp : 0<d) (unit : d%9=1) (basin : Basin d) : W (parent h) ≤ W d :=by
  apply Nat.le_of_not_gt
  intro cheaper
  exact unpaid (.inr (.inr (.inl ⟨d,dp,unit,cheaper,meet own.1 basin.1,meet own.2 basin.2⟩)))

theorem common {W : ℕ → ℕ} {a b : ℕ} (u : ¬Paid W a) (v : ¬Paid W b)
    (x : Basin (parent a)) (y : Basin (parent b)) : W (parent a)=W (parent b) :=
  Nat.le_antisymm (compare u x (by unfold parent;omega) (by unfold parent;omega) y)
    (compare v y (by unfold parent;omega) (by unfold parent;omega) x)

private theorem guard0 : Guard 0 :=by
  rintro (a|b|⟨i,w,eq,_⟩)
  · norm_num at a
  · norm_num at b
  · change 3*82=278+4^(i+11)*w at eq;omega

theorem at_guard {s L h : ℕ} {f : ℕ → ℕ} (guard : Guard h) :
    Row314TariffBottom.weight s f L (parent h)=f (parent h)*parent h :=
  ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega)

theorem small {s L h : ℕ} {f : ℕ → ℕ} (tariff : Protected s f)
    (unpaid : ¬Paid (Row314TariffBottom.weight s f L) h) (basin : Basin (parent h)) :
    Row314TariffBottom.weight s f L (parent h) ≤ 82*s :=by
  have q:=compare unpaid basin (d:=parent 0) (by decide) (by decide)
    (show Basin (parent 0) from ⟨⟨70,by decide +kernel⟩,⟨89,by decide +kernel⟩⟩)
  rw [at_guard guard0] at q
  change _ ≤ f 82*82 at q
  have price : Row314CompSixRank.price 82=1 :=by decide +kernel
  have cap:=tariff.dominated 82
  rw [price,Nat.mul_one] at cap
  exact q.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 82 cap)

theorem attainable {L s : ℕ} {D : ℕ → Prop} (lp : 0<L) (ne : ∃ h,D h)
    (valid : ∀ h,D h → Valid h) :
    Admits L s D ↔ ∃ M,0<M ∧ M≤82*s ∧ ∀ h,D h → parent h∣M :=by
  constructor
  · rintro ⟨f,tariff,fp,unpaid⟩
    obtain ⟨a,ha⟩:=ne
    let W:=Row314TariffBottom.weight s f L
    have pos : 0<W (parent a) :=by
      change 0<Row314TariffBottom.weight s f L (parent a)
      rw [at_guard (valid a ha).1]
      exact Nat.mul_pos (fp _) (by unfold parent;omega)
    refine ⟨W (parent a),pos,small tariff (unpaid a ha) (valid a ha).2.2.2.2,?_⟩
    intro h hh
    have same:=common (unpaid h hh) (unpaid a ha) (valid h hh).2.2.2.2 (valid a ha).2.2.2.2
    change parent h∣Row314TariffBottom.weight s f L (parent a)
    rw [←same,at_guard (valid h hh).1]
    exact dvd_mul_left _ _
  · rintro ⟨M,mp,room,div⟩
    refine ⟨WalletLeastCommonTariff.fee s M,WalletLeastCommonTariff.tariff mp room,
      WalletLeastCommonTariff.positive mp room,?_⟩
    intro h hh
    obtain ⟨g,branch,ex,miss,_⟩:=valid h hh
    exact fun paid=>miss ((WalletLeastCommonTariff.paid_iff room lp g branch ex (div h hh)).mp paid)

#print axioms compare
#print axioms common
#print axioms attainable
end CollatzConjecture.WalletConvergentOwners
