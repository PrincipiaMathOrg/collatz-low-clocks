import Collatz.Community.Ledger.RegistryPhysicalWords

/-! The existing physical ballot dynamic program counts Boolean word sets
with any prescribed positive-prefix and terminal odd-count tests. -/
namespace CollatzConjecture.RegistryBallotWords
open Finset RegistryPhysicalWords ParityCylinder FullHorizonOccupancy FullHorizonShare

abbrev Gate := ℕ → ℕ → Bool

def Pass (g : Gate) (w : List Bool) := ∀ i, 0 < i → i ≤ w.length → g i ((w.take i).count true)=true

def shell (m : ℕ) := Finset.Ico (2^m) (2^(m+1))

noncomputable def family (g : Gate) (m : ℕ) : Finset (List Bool) := by
  classical
  exact ((shell m).filter (fun n => prefixPass g m n=true)).image (bits m)

theorem pass_bits (g : Gate) (m n : ℕ) : Pass g (bits m n) ↔ prefixPass g m n=true := by
  constructor
  · intro h
    apply prefixPass_of_all
    intro i pos hi
    have v := h i pos (by simpa using hi)
    rwa [prefix_count hi] at v
  · intro yes i pos hi
    rw [bits_length] at hi
    rw [prefix_count hi]
    exact pass_at g yes pos hi

theorem mem_family {g : Gate} {m : ℕ} {w : List Bool} :
    w ∈ family g m ↔ w.length=m ∧ Pass g w := by
  classical
  constructor
  · intro mem
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨bits_length ..,(pass_bits g m n).mpr (Finset.mem_filter.mp hn).2⟩
  · rintro ⟨len,pass⟩
    obtain ⟨r,small,hit⟩ := realizes w
    rw [len] at small hit
    have shifted : bits m (r+2^m)=w := by
      have code := parityCode_add_pow m r 1
      rw [Nat.mul_one] at code
      exact (bits_of_code code).trans hit
    apply Finset.mem_image.mpr
    refine ⟨r+2^m,Finset.mem_filter.mpr ⟨?_,?_⟩,shifted⟩
    · apply Finset.mem_Ico.mpr
      rw [pow_succ];omega
    · exact (pass_bits g m _).mp (shifted ▸ pass)

theorem shell_injective (m : ℕ) : Set.InjOn (bits m) (shell m : Set ℕ) := by
  intro n hn v hv eq
  obtain ⟨rn,hit⟩ := parityCode_residue_surjective m (parityCode m n)
  have kn := (parityCode_eq_iff_mod_eq m _ rn hit n).mp rfl
  have kv := (parityCode_eq_iff_mod_eq m _ rn hit v).mp (code_of_bits eq).symm
  obtain ⟨ln,un⟩ := Finset.mem_Ico.mp hn
  obtain ⟨lv,uv⟩ := Finset.mem_Ico.mp hv
  rw [pow_succ] at un uv
  rw [Nat.mod_eq_sub_mod ln,Nat.mod_eq_of_lt (by omega)] at kn
  rw [Nat.mod_eq_sub_mod lv,Nat.mod_eq_of_lt (by omega)] at kv
  omega

theorem family_card (g : Gate) (m : ℕ) : (family g m).card=tot g m := by
  classical
  unfold family
  rw [Finset.card_image_of_injOn]
  · exact dyadic_ballot_total g m
  · intro n hn v hv e
    exact shell_injective m (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hv).1 e

theorem cell_card (g : Gate) (m k : ℕ) :
    ((family g m).filter (fun w => w.count true=k)).card=ballotCount g m k := by
  classical
  let src := (shell m).filter (fun n => prefixPass g m n=true ∧ shortcutOddCount m n=k)
  have equal : (family g m).filter (fun w => w.count true=k)=src.image (bits m) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hw,wc⟩ := Finset.mem_filter.mp hw
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨lo,pass⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_image.mpr ⟨n,Finset.mem_filter.mpr ⟨lo,pass,by simpa only [bits_count] using wc⟩,rfl⟩
    · intro hw
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨band,pass,odd⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨n,Finset.mem_filter.mpr ⟨band,pass⟩,rfl⟩,by simpa [bits_count] using odd⟩
  rw [equal,Finset.card_image_of_injOn]
  · exact dyadic_ballot_cell g m k
  · intro n hn v hv e
    exact shell_injective m (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hv).1 e

end CollatzConjecture.RegistryBallotWords
