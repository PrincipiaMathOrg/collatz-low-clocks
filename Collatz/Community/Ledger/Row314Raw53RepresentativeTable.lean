import Collatz.Community.Ledger.Row314Raw53RepresentativeCore

namespace CollatzConjecture.Row314Raw53RepresentativeTable
open Row314Raw53RepresentativeCore
open Row314Raw53Original6696 (Guard guards)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
private def parameters : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (25,2187,761,247235053,18),
  (26,2187,6157,1984253840,20),
  (27,2187,844,621274340,19),
  (28,6561,5437,60215410,20),
  (29,243,1210,23806764053,22),
  (30,6561,4897,1352705708,21),
  (31,243,1120,29622970394,23),
  (32,6561,4492,28472956439,22),
  (33,729,931,19173639952,23),
  (34,2187,4735,240582612289,24),
  (35,243,850,149051766073,25),
  (36,729,4006,859044106192,26),
  (37,81,688,3194965530535,27),
  (38,81,3196,65850127911071,29),
  (39,81,526,16694219432252,28),
  (40,81,2467,23651204421473,30),
  (41,27,418,63298385234399,30),
  (42,729,1819,62022513896062,29),
  (43,27,337,433519661603267,31),
  (44,243,1576,62341481730647,31),
  (45,81,283,494425788078284,31),
  (46,2187,1090,30931514989385,30),
  (47,81,283,602446864665194,32),
  (48,2187,1090,254826159848519,31),
  (49,81,283,5316013144234979,33),
  (50,2187,1090,1349257237918790,32),
  (51,81,283,1902362145717914,34),
  (52,2187,1090,1706825499258533,33),
  (53,81,283,45204373570913180,35),
  (54,2187,1090,3364766836902221,34),
  (55,81,283,52665109590309776,36),
  (56,2187,1090,21285404539801556,35),
  (57,81,283,208355296901856344,37),
  (58,2187,1090,147296859289725398,36),
  (59,81,283,325122937385516270,38),
  (60,2187,1090,166758132703668719,37),
  (61,81,283,3789827961930741437,39),
  (62,2187,1090,969350923073371595,38),
  (63,81,283,7401495518594404379,40),
  (64,2187,1090,220443798177656663,39),
  (65,81,283,28346744374677544787,41),
  (66,2187,1090,7763873760543822998,40),
  (67,81,283,7582684639569113690,42),
  (68,2187,1090,10382029867554215549,41),
  (69,81,283,292911859949896778192,43),
  (70,2187,1090,21463896042104706563,42),
  (71,81,283,342780257735373987755,44),
  (72,2187,1090,303322768501798472846,43),
  (73,81,283,2103530634895801552469,45),
  (74,2187,1090,596781164695203066965,44),
  (75,81,283,4901249771041539075326,46),
  (76,2187,1090,1555453138477964937215,45),
  (77,81,283,352335533411466395522,47)]

def entry (i : Fin 53) : Chart :=
  let row := guards[i.val]'(by have h := i.isLt; exact h)
  let p := parameters[i.val]'(by have h := i.isLt; exact h)
  ⟨row,p.1,(p.2.1,p.2.2.1),p.2.2.2.1,p.2.2.2.2⟩

def shapes : List (ℕ × ℕ) := [(2187,761), (2187,6157), (2187,844), (6561,5437), (243,1210), (6561,4897), (243,1120), (6561,4492), (729,931), (2187,4735), (243,850), (729,4006), (81,688), (81,3196), (81,526), (81,2467), (27,418), (729,1819), (27,337), (243,1576), (81,283), (2187,1090)]
theorem count : shapes.length=22 := rfl
theorem physical_checks (i : Fin 53) : check (entry i)=true :=
  (by decide +kernel : ∀ j : Fin 53, check (entry j)=true) i
theorem listed (i : Fin 53) : (entry i).shape ∈ shapes :=
  (by decide +kernel : ∀ j : Fin 53, (entry j).shape ∈ shapes) i

theorem every_guard (g : Guard) (mem : g ∈ guards) : ∃ i : Fin 53, (entry i).g=g := by
  obtain ⟨k,lt,eqn⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨k,lt⟩,eqn⟩

def separated (i j : Fin 53) : Prop :=
  i=j ∨ (entry i).shape≠(entry j).shape ∨
    (entry i).first % Nat.gcd (3^(entry i).trits) (3^(entry j).trits) ≠
    (entry j).first % Nat.gcd (3^(entry i).trits) (3^(entry j).trits)

instance (i j : Fin 53) : Decidable (separated i j) := by unfold separated; infer_instance
set_option maxRecDepth 40000 in
theorem separate : ∀ i j : Fin 53, separated i j := by decide +kernel

private theorem residue (c : Chart) (X m : ℕ) (hit : Reads c X) (dvd : m ∣ 3^c.trits) :
    Nat.ModEq m X c.first := by
  obtain ⟨k,rfl⟩ := (reads_iff c X).mp hit
  have zero : Nat.ModEq m (3^c.trits*k) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd k)
  simpa only [x,Nat.add_zero] using zero.add_left c.first

/-- At a specified head in one comparison family the actual issuer and its tariff are unique. -/
theorem unique (i j : Fin 53) (p : (entry i).shape=(entry j).shape) (X : ℕ)
    (a : Reads (entry i) X) (b : Reads (entry j) X) : i=j := by
  rcases separate i j with eqn | neq | apart
  · exact eqn
  · exact (neq p).elim
  · exact (apart ((residue _ _ _ a (Nat.gcd_dvd_left _ _)).symm.trans
      (residue _ _ _ b (Nat.gcd_dvd_right _ _)))).elim

def Settled (p : ℕ × ℕ) : Prop := ∀ (X : ℕ) (i : Fin 53), (entry i).shape=p →
    Reads (entry i) X → Payment p X (issuer (entry i) (parameter (entry i) X))

/-- Exact equivalence of the donor obligations on the 53 literal guards. -/
theorem payments_iff : (∀ p ∈ shapes, Settled p) ↔
    ∀ (i : Fin 53) (k : ℕ), Row314RunOneSourceOriginalClient.Witness (issuer (entry i) k) := by
  constructor
  · intro settled i k
    apply (payment_iff _ (physical_checks i) k).mp
    have hit := (reads_iff (entry i) _).mpr ⟨k,rfl⟩
    simpa only [recover] using settled _ (listed i) (x (entry i) k) i rfl hit
  · intro witness p _ X i eqn hit
    obtain ⟨k,rfl⟩ := (reads_iff (entry i) X).mp hit
    rw [recover,←eqn]
    exact (payment_iff _ (physical_checks i) k).mpr (witness i k)

theorem all_signed_original (settled : ∀ p ∈ shapes, Settled p) (g : Guard)
    (mem : g ∈ guards) (k : ℕ) {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (Row314Raw53Original6696.signedBuyer g k)) :
    ThreeLowPairRank.Q P (Row314Raw53Original6696.signedBuyer g k) := by
  obtain ⟨i,rfl⟩ := every_guard g mem
  exact original (entry i) mem k (payments_iff.mp settled i k) inv prior

#print axioms physical_checks
#print axioms unique
#print axioms payments_iff
#print axioms all_signed_original
end CollatzConjecture.Row314Raw53RepresentativeTable
