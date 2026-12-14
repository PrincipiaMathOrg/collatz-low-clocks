import Collatz.Community.Ledger.SparseShare

/-!
# A finite counting transfer with the actual original sparse denominator

Each sufficiently large live source n maps to a funded sparse parent b
with 5b ≤ n. Its low binary digits agree with an address recovered from
b, and its quotient at the recovered binary scale lies in [A,2A).
The quotient offset gives at most A live sources per funded parent.
Composing with the published 18,822-ray count gives a bound at every
physical cutoff. Its additive constant is independent of that cutoff.
-/

namespace CollatzConjecture.OriginalSourceShareTransfer

open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (drops)
open SparseShare (liveUpTo)

noncomputable def sites (Y : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 Y).filter S

noncomputable def funded (F : ℕ→Prop) (Y : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 Y).filter (fun b => S b ∧ F b)

/-- The clocks and congruences of a particular construction enter only
through its recoverable address and scale. -/
def Transfer (F : ℕ→Prop) (A N : ℕ) (scale address : ℕ→ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → drops n (n.log2+1) n=false →
    ∃ b : ℕ, 0 < b ∧ S b ∧ F b ∧ 5*b ≤ n ∧ A*2^(scale b) ≤ n ∧
      n < (2*A)*2^(scale b) ∧ n ≡ address b [MOD 2^(scale b)]

private theorem quotient {n A e : ℕ} (low : A*2^e ≤ n) (high : n < (2*A)*2^e) :
    A ≤ n/2^e ∧ n/2^e < 2*A := by
  exact ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr low,
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr high⟩

theorem live_count {F : ℕ→Prop} {A N : ℕ} {scale address : ℕ→ℕ}
    (transfer : Transfer F A N scale address) (Y : ℕ) :
    (liveUpTo (5*Y)).card ≤ N + A*(funded F Y).card := by
  classical
  let large := (liveUpTo (5*Y)).filter (fun n => N ≤ n)
  choose! B pos live yes cash lower upper congr using transfer
  have info (n : ℕ) (hn : n∈large) :
      N ≤ n ∧ drops n (n.log2+1) n=false ∧ n ≤ 5*Y := by
    obtain ⟨mem,size⟩ := Finset.mem_filter.mp hn
    obtain ⟨shell,ok⟩ := SparseShare.mem_liveUpTo.mp mem
    exact ⟨size,ok,shell.2⟩
  let tag (n : ℕ) := n/2^(scale (B n))-A
  have inject : large.card ≤ ((Finset.range A) ×ˢ (funded F Y)).card := by
    apply Finset.card_le_card_of_injOn (fun n => (tag n,B n))
    · intro n hn
      obtain ⟨sz,ok,cap⟩ := info n hn
      obtain ⟨ql,qh⟩ := quotient (lower n sz ok) (upper n sz ok)
      have price := cash n sz ok
      have fs : B n∈funded F Y := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_Icc.mpr ⟨pos n sz ok,by omega⟩,live n sz ok,yes n sz ok⟩
      exact Finset.mk_mem_product (Finset.mem_range.mpr (by dsimp [tag];omega)) fs
    · intro n hn m hm eq
      obtain ⟨sn,en,_⟩ := info n hn
      obtain ⟨sm,em,_⟩ := info m hm
      have be : B n=B m := congrArg Prod.snd eq
      have te : tag n=tag m := congrArg Prod.fst eq
      have qn := (quotient (lower n sn en) (upper n sn en)).1
      have qm := (quotient (lower m sm em) (upper m sm em)).1
      have rn := congr n sn en
      have rm := congr m sm em
      dsimp [tag] at te
      rw [be] at qn rn te
      have de : n / 2^(scale (B m))=m / 2^(scale (B m)) := by omega
      have re : n % 2^(scale (B m))=m % 2^(scale (B m)) := rn.trans rm.symm
      calc n = n%2^(scale (B m))+2^(scale (B m))*(n/2^(scale (B m))) := (Nat.mod_add_div ..).symm
        _ = m := by rw [re,de,Nat.mod_add_div]
  rw [Finset.card_product,Finset.card_range] at inject
  have sub : liveUpTo (5*Y) ⊆ Finset.range N ∪ large := by
    intro n hn
    by_cases lt : n < N
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr lt))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hn,by omega⟩))
  have ct := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
  rw [Finset.card_range] at ct
  omega

/-- The bound uses the original S at precisely Y on both sides. -/
theorem original_count {F : ℕ→Prop} {A N : ℕ} {scale address : ℕ→ℕ}
    (transfer : Transfer F A N scale address) (Y : ℕ) (big : 51208120046 ≤ Y) :
    (sites Y).card ≤ 18822*N+(18822*A)*(funded F Y).card := by
  classical
  have base : (sites Y).card ≤ 18822*(liveUpTo (5*Y)).card := by
    refine le_trans ?_ (SparseShare.sparse_count Y big)
    apply Finset.card_le_card
    intro b hb
    obtain ⟨rng,yes⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨rng,yes⟩
  calc _ ≤ 18822*(N+A*(funded F Y).card) := base.trans (Nat.mul_le_mul_left 18822 (live_count transfer Y))
    _ = _ := by ring

private theorem mono_sites {X Y : ℕ} (le : X ≤ Y) : sites X⊆sites Y := by
  classical
  intro b hb
  obtain ⟨lo,s⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp lo).1,
    (Finset.mem_Icc.mp lo).2.trans le⟩,s⟩

theorem arbitrarily_many (n : ℕ) : ∃ Y : ℕ, n ≤ (sites Y).card := by
  classical
  induction n with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨X,num⟩ := ih
    let b:=10+144*TriplingMersenneArithmetic.parentIndex X
    have live := TriplingMersenneSupport.in_sparse X
    have growth (d : ℕ) : d+1 ≤ 2^d := by
      induction d with
      | zero => decide
      | succ d ih => rw [pow_succ];omega
    have big := growth (TriplingMersenneArithmetic.exponent X+1)
    rw [TriplingMersenneArithmetic.power_eq] at big
    unfold TriplingMersenneArithmetic.exponent at big
    have xb : X < b := by dsimp [b];omega
    have absent : b∉sites X := fun mem =>
      xb.not_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp mem).1).2
    have inside : insert b (sites X) ⊆ sites b := by
      intro z mem
      rcases Finset.mem_insert.mp mem with rfl|old
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,live⟩
      · exact mono_sites xb.le old
    have count := Finset.card_le_card inside
    rw [Finset.card_insert_of_notMem absent] at count
    exact ⟨b,by omega⟩

/-- For all sufficiently large cutoffs the funded family has relative
share at least 1/(37644 A). The preceding finite inequality gives the
stronger limiting bound 1/(18822 A) with an explicit additive loss. -/
theorem eventual_share {F : ℕ→Prop} {A N : ℕ} {scale address : ℕ→ℕ}
    (transfer : Transfer F A N scale address) :
    ∃ Y₀ : ℕ, ∀ Y≥Y₀, (sites Y).card ≤ (37644*A)*(funded F Y).card := by
  obtain ⟨z,large⟩ := arbitrarily_many (2*(18822*N))
  refine ⟨max 51208120046 z,?_⟩
  intro Y cap
  have bySize := (le_max_left 51208120046 z).trans cap
  have byPop := (le_max_right 51208120046 z).trans cap
  have total := large.trans (Finset.card_le_card (mono_sites byPop))
  have cnt := original_count transfer Y bySize
  rw [show 37644*A=2*(18822*A) by ring,Nat.mul_assoc]
  omega

#print axioms original_count
#print axioms eventual_share

end CollatzConjecture.OriginalSourceShareTransfer
