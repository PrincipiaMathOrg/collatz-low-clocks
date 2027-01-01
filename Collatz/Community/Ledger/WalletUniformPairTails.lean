import Collatz.Community.Ledger.PairedWalkDensity
namespace CollatzConjecture.WalletUniformPairTails
open Finset Filter Topology
open WalletPairedWords (Arm)
open WalletPairedAll (Compatible)
open PairedWalk (words count fraction compatible_density)
open scoped Classical
noncomputable section
abbrev Pair := Arm×Arm
def miss (p : Pair) (d a s : ℕ) := (range (2^d)).filter
  (fun i=>(a+s*i)%2^d∉words p.1 p.2 d)

theorem one (p : Pair) (d a s : ℕ) (unit : Odd s) :
    (miss p d a s).card+(words p.1 p.2 d).card≤2^d :=by
  let N:=2^d
  let f:=fun i=>(a+s*i)%N
  let bad:=range N \ words p.1 p.2 d
  have bound : (miss p d a s).card≤bad.card :=by
    apply card_le_card_of_injOn f
    · intro r hr
      have pick:=mem_filter.mp hr
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),pick.2⟩
    · intro l hl r hr same
      have cong:a+s*l≡a+s*r [MOD N]:=same
      have cop : N.Coprime s :=(Nat.coprime_two_right.mpr unit).symm.pow_left _
      exact ((Nat.ModEq.add_left_cancel' a cong).cancel_left_of_coprime cop).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hl).1) (mem_range.mp (mem_filter.mp hr).1)
  have sub : words p.1 p.2 d⊆range N:=filter_subset _ _
  rw [show bad=range N \ words p.1 p.2 d from rfl,card_sdiff_of_subset sub,card_range] at bound
  have cap:=card_le_card sub
  rw [card_range] at cap
  omega

theorem both (p q : Pair) (d a s b u : ℕ) (hs : Odd s) (hu : Odd u) :
    ((miss p d a s ∪ miss q d b u).card:ℝ) / 2^d ≤
      (1-fraction p.1 p.2 d)+(1-fraction q.1 q.2 d) :=by
  have h:=Nat.le_trans (card_union_le ..) (Nat.add_le_add (show (miss p d a s).card≤(miss p d a s).card from le_rfl) (le_refl (miss q d b u).card))
  have l:=one p d a s hs
  have r:=one q d b u hu
  have su : (miss p d a s ∪ miss q d b u).card + (words p.1 p.2 d).card + (words q.1 q.2 d).card ≤ 2^d+2^d :=by omega
  have real : ((miss p d a s ∪ miss q d b u).card:ℝ)+(words p.1 p.2 d).card+(words q.1 q.2 d).card ≤ (2:ℝ)^d+2^d :=by exact_mod_cast su
  unfold fraction count
  have pos : (0:ℝ)<2^d :=by positivity
  field_simp
  linarith

theorem uniform (table : Finset Pair) (compatible : ∀ p∈table,Compatible p.1 p.2)
    {ε : ℝ} (positive : 0<ε) :
    ∃ K,∀ d≥K,∀ p∈table,∀ q∈table,∀ a s b u : ℕ, Odd s → Odd u →
      2*((miss p d a s ∪ miss q d b u).card:ℝ)/2^d < ε :=by
  have good : ∀ p∈table,∀ᶠ d in atTop, 1-ε/4<fraction p.1 p.2 d :=by
    intro p mem
    exact (compatible_density (compatible p mem)).eventually (Ioi_mem_nhds (by linarith))
  have all : ∀ᶠ d in atTop,∀ p∈table,1-ε/4<fraction p.1 p.2 d :=by
    exact (Filter.eventually_all_finset _).2 good
  obtain ⟨K,hK⟩:=Filter.eventually_atTop.1 all
  refine ⟨K,?_⟩
  intro d hd p hp q hq a s b u hs hu
  have A:=hK d hd p hp
  have B:=hK d hd q hq
  have C:=both p q d a s b u hs hu
  rw [mul_div_assoc]
  linarith

#print axioms one
#print axioms both
#print axioms uniform
end
end CollatzConjecture.WalletUniformPairTails
