import Collatz.Community.Ledger.ThreeRemaining303AndSeed
import Collatz.Community.Ledger.ThreeRow314Height37Residue

/-! # The current Three remainder at W303

Reprice DreamingOfClouds's complete height-37 certificate at W303,
using its unchanged ordinary walks and exhaustive cofactor coverage.
All 319 literal helper occurrences remain affordable. Two helper tariff
bounds rise to 384; their actual same-parent inequalities still hold.
This is a new payment at W303, not an implication between Below ranks.

The single export removes the entire height-37 family, so row314 is paid
at every height >=36. It preserves the whole303 heights31/33/35/>=37,
row224 exact20/>=22, and the guarded unbounded seed314 family.
Still open: row303 heights36/34/32/<=30, row224 below20/21, and the
remaining low314 guards. No whole profile or Collatz conclusion follows.
The coordinating root wrote, checked and reviewed this proof directly.
-/

namespace CollatzConjecture.ThreeRemainingAtW303
open TriplingNineStackedThree ThreeSaturated303ResidueRank
open ThreeRow314Height38Residue ThreeRow314Height34Residue
open ThreeRow314Height37Residue ThreeRow303LowW303H35H33
open private source_floor from Collatz.Community.Ledger.ThreeSeed314SameRank

private def okHelper (b0 Bc : ℕ) (h : ℕ × ℕ × ℕ) : Bool :=
  decide (wW h.1 h.2.1 h.2.2 ≠ 0) &&
    decide (wW h.1 h.2.1 h.2.2 * h.1 < 243*b0) &&
    decide (wW h.1 h.2.1 h.2.2 * (2^h.2.1*3^h.2.2) ≤ 243*Bc)

section Payment
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

private theorem helper_paid (b0 Bc m : ℕ) (h : ℕ × ℕ × ℕ) (hok : okHelper b0 Bc h = true)
    (floor : 243*(b0 + Bc*m) ≤ W303 (b0 + Bc*m))
    (below : TriplingAgreementBelowWith W303 P (b0 + Bc*m)) :
    P ((arm h.1 h.2.1 h.2.2).1 + 3^(arm h.1 h.2.1 h.2.2).2*m) ↔
      P ((arm (9*h.1-1) h.2.1 (h.2.2+2)).1 + 3^(arm (9*h.1-1) h.2.1 (h.2.2+2)).2*m) := by
  obtain ⟨c, S, E⟩ := h
  dsimp only at hok ⊢
  simp only [okHelper, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hw, hc⟩, hS⟩ := hok
  obtain ⟨pos, m9, cap⟩ := wW_spec c S E m hw
  have c1 : 1 ≤ c := by
    have := (wW_spec c S E 0 hw).2.1
    simp only [Nat.mul_zero, Nat.add_zero] at this
    omega
  have q : P (c + 2^S*3^E*m) ↔ P (9*(c + 2^S*3^E*m) - 1) := by
    apply below _ pos m9
    have e1 : wW c S E * (c + 2^S*3^E*m) =
        wW c S E * c + wW c S E * (2^S*3^E) * m := by ring
    have h3 : wW c S E * (2^S*3^E) * m ≤ 243*Bc*m := Nat.mul_le_mul_right m hS
    have e2 : 243*(b0 + Bc*m) = 243*b0 + 243*Bc*m := by ring
    omega
  have e9 : 9*(c + 2^S*3^E*m) - 1 = (9*c - 1) + 2^S*3^(E+2)*m := by
    have : 9*(2^S*3^E*m) = 2^S*3^(E+2)*m := by ring
    omega
  rw [e9] at q
  rw [← arm_iff hp, ← arm_iff hp]
  exact q

private theorem walk_paid (b0 Bc m : ℕ) (floor : 243*(b0 + Bc*m) ≤ W303 (b0 + Bc*m))
    (below : TriplingAgreementBelowWith W303 P (b0 + Bc*m)) :
    ∀ (cert : List (ℕ × ℕ × ℕ)) (cur fin : ℕ × ℕ), cert.all (okHelper b0 Bc) = true →
      walk cur cert = some fin → (P (cur.1 + 3^cur.2*m) ↔ P (fin.1 + 3^fin.2*m)) := by
  intro cert
  induction cert with
  | nil => intro cur fin _ hw; simp only [walk, Option.some.injEq] at hw; rw [hw]
  | cons h rest ih =>
    intro cur fin hall hw
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hh := helper_paid hp b0 Bc m h hall.1 floor below
    simp only [walk] at hw
    by_cases h1 : cur = arm h.1 h.2.1 h.2.2
    · rw [ite_eq_left h1] at hw
      rw [h1]; exact hh.trans (ih _ _ hall.2 hw)
    · rw [ite_eq_right h1] at hw
      by_cases h2 : cur = arm (9*h.1-1) h.2.1 (h.2.2+2)
      · rw [ite_eq_left h2] at hw
        rw [h2]; exact hh.symm.trans (ih _ _ hall.2 hw)
      · rw [ite_eq_right h2] at hw
        exact absurd hw (by simp)

/-- **Soundness of one checked class at the actual W303 caller.** -/
private theorem class_paid (a t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : check a t r cert = true)
    (prices : cert.all (okHelper ((2^(a+4)*r+2)/9) (2^(a+4+t)*9)) = true)
    (h n m : ℕ) (hh : 46 + 162*h = 2^a*n) (hm : n = r + 2^t*81*m)
    (below : TriplingAgreementBelowWith W303 P (82 + 288*h)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  have floor : 243*(82 + 288*h) ≤ W303 (82 + 288*h) := by
    exact source_floor h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h9, _⟩, hw⟩ := hc
  set b0 := (2^(a+4)*r + 2)/9 with hb0
  have e9 : 9*b0 = 2^(a+4)*r + 2 := by omega
  have hb : 82 + 288*h = b0 + 2^(a+4+t)*9*m := by
    have h1 : 9*(82 + 288*h) = 2 + 16*(46 + 162*h) := by ring
    rw [hh, hm] at h1
    have h2 : 2 + 16*(2^a*(r + 2^t*81*m)) = 9*(b0 + 2^(a+4+t)*9*m) := by
      rw [mul_add 9, e9]; ring
    omega
  rw [hb] at below floor ⊢
  have lo : P (b0 + 2^(a+4+t)*9*m) ↔ P ((arm b0 (a+4+t) 2).1 + 3^(arm b0 (a+4+t) 2).2*m) := by
    rw [show b0 + 2^(a+4+t)*9*m = b0 + 2^(a+4+t)*3^2*m by norm_num]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by omega
  have up : P (9*(b0 + 2^(a+4+t)*9*m) - 1) ↔
      P ((arm (9*b0-1) (a+4+t) 4).1 + 3^(arm (9*b0-1) (a+4+t) 4).2*m) := by
    have : 9*(b0 + 2^(a+4+t)*9*m) - 1 = (9*b0 - 1) + 2^(a+4+t)*3^4*m := by
      have : 9*(2^(a+4+t)*9*m) = 2^(a+4+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walk_paid hp b0 _ m floor below cert _ _ prices hw

private theorem height37 (h n : ℕ) (hn : n%2=1)
    (hh : 46+162*h=2^37*n)
    (below : TriplingAgreementBelowWith W303 P (82+288*h)) :
    P (82+288*h) ↔ P (9*(82+288*h)-1) := by
  have costs : tab37.all (fun e => e.2.2.all
      (okHelper ((2^(37+4)*e.2.1+2)/9) (2^(37+4+e.1)*9))) = true := by
    decide +kernel
  obtain ⟨e0, he0, hr0⟩ := covers_sound 37 1 [(1,77,[])]
    (by decide +kernel) le_rfl (by decide) h n hn hh
  simp only [List.mem_singleton] at he0
  subst he0
  obtain ⟨e, he, hr⟩ := covT_sound tab37 43 1 77 n tab37_cov hr0
  have checked := List.all_eq_true.mp tab37_ok e he
  have paid := List.all_eq_true.mp costs e he
  have hm : n = e.2.1 + 2^e.1*81*(n/(2^e.1*81)) := by
    have := Nat.mod_add_div n (2^e.1*81)
    rw [hr] at this
    omega
  exact class_paid hp 37 e.1 e.2.1 e.2.2 checked paid h n _ hh hm below

end Payment

private theorem odd_quotient (a X n : ℕ)
    (eq : X=2^a*n) (stop : ¬2^(a+1)∣X) : n%2=1 := by
  by_contra no
  have even : n%2=0 := by omega
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero even
  apply stop
  refine ⟨k, ?_⟩
  rw [eq,hk,pow_succ]
  ring

theorem residue_agreement_iff_remaining
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 →
      (P n ↔ P (9 * n - 1))) ↔
    ((∀ k : ℕ,
        ¬ (((2 ^ 20 ∣ 56 + 72 * k) ∧ ¬ (2 ^ 21 ∣ 56 + 72 * k)) ∨
          (2 ^ 22 ∣ 56 + 72 * k)) →
        TriplingAgreementBelowWith W303 P (244 + 288 * k) →
        (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
     (∀ i : ℕ,
        ¬ ((2 ^ 37 ∣ 272 + 432 * i) ∨
          ((2 ^ 31 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 32 ∣ 272 + 432 * i)) ∨
          ((2 ^ 33 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 34 ∣ 272 + 432 * i)) ∨
          ((2 ^ 35 ∣ 272 + 432 * i) ∧ ¬ (2 ^ 36 ∣ 272 + 432 * i))) →
        TriplingAgreementBelowWith W303 P (91 + 144 * i) →
        (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
     (∀ h : ℕ,
        ¬ ((2 ^ 36 ∣ 46 + 162 * h) ∨
          ((2 ^ 32 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 33 ∣ 46 + 162 * h)) ∨
          ((2 ^ 34 ∣ 46 + 162 * h) ∧ ¬ (2 ^ 35 ∣ 46 + 162 * h)) ∨
          (2 ^ 61 ∣ 56 + 216 * h) ∨
          (∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧
            (3^(g+8)*w)%32=19)) →
        TriplingAgreementBelowWith W303 P (82 + 288 * h) →
        (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))) := by
  constructor
  · intro all
    exact ⟨fun k _ _ => all _ (by omega) (by omega),
           fun i _ _ => all _ (by omega) (by omega),
           fun h _ _ => all _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩
    apply (ThreeRemaining303AndSeed.residue_agreement_iff_remaining hp).mpr
    refine ⟨row224,row303,?_⟩
    intro h missing below
    simp only [not_or] at missing
    obtain ⟨n38,n32,n34,n36,n61,nseed⟩ := missing
    by_cases high36 : 2^36 ∣ 46+162*h
    · have at37 : 2^37 ∣ 46+162*h := by
        by_contra no
        exact n36 ⟨high36,no⟩
      obtain ⟨n,eq⟩ := at37
      exact height37 hp h n (odd_quotient 37 _ n eq n38) eq below
    · apply row314 h _ below
      simp only [not_or]
      exact ⟨high36,n32,n34,n61,nseed⟩

#print axioms residue_agreement_iff_remaining
end CollatzConjecture.ThreeRemainingAtW303
