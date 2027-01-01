import Collatz.Community.Ledger.PowerSingleHeight
import Mathlib.Data.Nat.ModEq

/-!
# Direct meeting on a first-height progression

The 252-step condition of n-c3a59ad26c already gives a synchronous
meeting in 58 shortcut steps. All higher congruence refinements can be
discarded. We keep the buyer address test separate from actual demand.
-/
namespace CollatzConjecture.HeightPair58
set_option maxHeartbeats 12000000
set_option maxRecDepth 85000
set_option exponentiation.threshold 8192

def N (q : ℕ) := 3^38 * (638 + 729*q + 1) + 11*2^36

abbrev root : ℕ := 143575983671006953

private theorem linear (q : ℕ) : N q = 3^44*q + (3^38*639 + 11*2^36) := by
  unfold N
  ring

/-- Exact congruence for the orbit comparison. -/
theorem residue (q : ℕ) : 2^58 ∣ N q ↔ q % 2^58 = root := by
  have lift : N root ≡ 0 [MOD 2^58] := by decide
  have odd : Nat.gcd (2^58) (3^44) = 1 := by decide
  have small : root % 2^58 = root := by decide
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro hz
    have h := hz.trans lift.symm
    rw [linear, linear root] at h
    have u := Nat.ModEq.cancel_left_of_coprime odd (Nat.ModEq.add_right_cancel' _ h)
    exact Eq.trans u small
  · intro hr
    have h : q ≡ root [MOD 2^58] := hr.trans small.symm
    apply Nat.ModEq.trans _ lift
    rw [linear, linear root]
    exact (h.mul_left _).add_right _

/-- For odd affine slope, the dyadic test cuts out one residue class. -/
theorem unique_class (q b k : ℕ) (hb : b%2 = 1) :
    ∃ r < 2^k, ∀ i, 2^k ∣ N (q+b*i) ↔ i%2^k = r := by
  have cb : Nat.Coprime 2 b := by
    change Nat.gcd 2 b = 1
    rw [Nat.gcd_rec, hb]
    decide
  have c : Nat.Coprime (2^k) (3^44) := (show Nat.Coprime 2 3 by decide).pow_left k |>.pow_right 44
  have test (u v : ℕ) : N (q+b*u) ≡ N (q+b*v) [MOD 2^k] ↔ u ≡ v [MOD 2^k] := by
    rw [linear, linear (q+b*v)]
    constructor
    · intro h
      have e := Nat.ModEq.cancel_left_of_coprime c (Nat.ModEq.add_right_cancel' _ h)
      exact Nat.ModEq.cancel_left_of_coprime (cb.pow_left k) (Nat.ModEq.add_left_cancel' q e)
    · intro h
      exact (((h.mul_left b).add_left q).mul_left _).add_right _
  let F : Fin (2^k) → Fin (2^k) := fun i => ⟨_, Nat.mod_lt (N (q+b*i.val)) (by positivity)⟩
  have injective : Function.Injective F := by
    intro i j h
    have u := (test i j).mp (congrArg Fin.val h)
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using u
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective injective ⟨0, by positivity⟩
  have h0 : N (q+b*r.val) % 2^k = 0 := congrArg Fin.val hr
  refine ⟨r.val, r.isLt, fun i => ?_⟩
  simpa only [Nat.ModEq, h0, Nat.mod_eq_of_lt r.isLt, Nat.dvd_iff_mod_eq_zero] using test i r.val

/-- This tests only the necessary physical buyer address. -/
theorem buyer_bit {q b i k : ℕ} (j a : ℕ) (ha : a%2=1) (hb : b%2=1)
    (hk : 0 < k) (h : 2^k ∣ N (q+b*i)) :
    (7570+9216*(j+a*i))%18432 = 7570 ↔ j%2 ≠ q%2 := by
  have even : 2 ∣ N (q+b*i) := dvd_trans (by simpa using Nat.pow_dvd_pow 2 hk) h
  have ma : a*i%2 = i%2 := by rw [Nat.mul_mod, ha, one_mul, Nat.mod_mod]
  have mb : b*i%2 = i%2 := by rw [Nat.mul_mod, hb, one_mul, Nat.mod_mod]
  rw [Nat.dvd_iff_mod_eq_zero, linear, Nat.add_mod, Nat.mul_mod,
      show (3:ℕ)^44%2=1 by decide, one_mul, show (3^38*639+11*2^36:ℕ)%2=1 by decide] at even
  omega

theorem possible {a b k : ℕ} (j q : ℕ) (ha : a%2=1) (hb : b%2=1) (hk : 0 < k) :
    (∃ i, 2^k ∣ N (q+b*i) ∧ (7570+9216*(j+a*i))%18432=7570) ↔ j%2 ≠ q%2 := by
  constructor
  · rintro ⟨i,h,d⟩
    exact (buyer_bit j a ha hb hk h).mp d
  · intro h
    obtain ⟨r,lt,eq⟩ := unique_class q b k hb
    have hit := (eq r).mpr (Nat.mod_eq_of_lt lt)
    exact ⟨r,hit,(buyer_bit j a ha hb hk hit).mpr h⟩

theorem original_excluded {k i : ℕ} (hk : 0 < k) (h : 2^k ∣ N (472990+1594323*i)) :
    (7570+9216*(648+2187*i))%18432 = 16786 := by
  have miss := mt (buyer_bit 648 2187 (by decide) (by decide) hk h).mp (by decide)
  omega

open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value label from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

private def lo : Form := ⟨638 + 729*root,729*2^58⟩
private def hi : Form := ⟨5744 + 6561*root,6561*2^58⟩

private theorem equality : endpoint lo 58 = endpoint hi 58 := by decide +kernel

/-- Plain shortcut equality. No rank, price or admissibility hypotheses. -/
theorem meeting {q : ℕ} (h : 2^58 ∣ N q) :
    shortcutStep^[58] (638+729*q) = shortcutStep^[58] (5744+6561*q) := by
  let t := q / 2^58
  have eq : q = root + 2^58*t := by
    have e := Nat.mod_add_div q (2^58)
    rw [(residue q).mp h] at e
    exact e.symm
  have a : 638+729*q = value lo t := by
    change _ = 638+729*root+729*2^58*t
    rw [eq]
    ring
  have b : 5744+6561*q = value hi t := by
    change _ = 5744+6561*root+6561*2^58*t
    rw [eq]
    ring
  rw [a,b,endpoint_value lo 58 t (by decide),endpoint_value hi 58 t (by decide),equality]

theorem after {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {q k : ℕ} (hk : 58 ≤ k) (h : 2^k ∣ N q) :
    P (638+729*q) ↔ P (5744+6561*q) := by
  have e := meeting (dvd_trans (Nat.pow_dvd_pow 2 hk) h)
  exact (label inv 58 _).trans ((iff_of_eq (congrArg P e)).trans (label inv 58 _).symm)

/-- No smaller modulus forces equality by this clock. -/
theorem sharp :
    let q := root + 2^57
    2^57 ∣ N q ∧ shortcutStep^[58] (638+729*q) ≠ shortcutStep^[58] (5744+6561*q) := by
  decide +kernel

/-- Packet (135,2187), zero-based call 9. This checks its arithmetic
    after decoding. No assertion of demand or of table membership. -/
theorem replacement (t : ℕ) :
    let i := 284007539718908191 + 2^58*t
    let j := 135+2187*i
    let q := 891124+14348907*i
    let y := 7570+9216*j
    y%18432=7570 ∧ 0 < q ∧ q < 959*y ∧ 2^58 ∣ N q := by
  dsimp only
  have hit : 2^58 ∣ N (891124+14348907*(284007539718908191 + 2^58*t)) := by
    rw [residue]
    unfold root
    omega
  exact ⟨(buyer_bit 135 2187 (by decide) (by decide) (by decide) hit).mpr (by decide),
    by omega, by omega, hit⟩

#print axioms residue
#print axioms possible
#print axioms original_excluded
#print axioms meeting
#print axioms after
#print axioms sharp
#print axioms replacement
end CollatzConjecture.HeightPair58

namespace CollatzConjecture.HeightPair58
open PowerOneHeight (Source After)
open PowerPairTransfer (Inv)
set_option maxHeartbeats 35000000
set_option maxRecDepth 85000

theorem packet (i : ℕ) : Source (135 + 2187*i) (891124 + 14348907*i) := by
  refine ⟨?_, by omega, by omega⟩
  refine Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ?_))))))))
  refine ⟨i, rfl, ⟨⟨891124,14348907⟩,0,false⟩, ?_, rfl⟩
  exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))

theorem packet_after (t : ℕ) {P : ℕ → Prop} (inv : Inv P) :
    let i := 284007539718908191 + 2^58*t
    let j := 135+2187*i
    let q := 891124+14348907*i
    (7570+9216*j)%18432=7570 ∧ Source j q ∧ After P q := by
  have e := replacement t
  exact ⟨e.1,packet _,after inv le_rfl e.2.2.2⟩

#print axioms packet
#print axioms packet_after
end CollatzConjecture.HeightPair58
