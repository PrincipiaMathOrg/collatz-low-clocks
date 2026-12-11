import Collatz.Community.Ledger.RegistryPhysicalWords

/-! Every denominator word used in the registry comparison has a
distinct original row-zero parent in the specified dyadic band. -/
namespace CollatzConjecture.RegistryRowZeroWordCount
open Function RegistryPhysicalWords ParityCylinder FullHorizonOccupancy

/-- Non-strict prefix inequalities suffice, including the empty prefix. -/
def Denominator (m : ℕ) (w : List Bool) := w.length=m ∧ w.take 6=bits 6 39 ∧
  (∀ i ≤ m, 2^i ≤ 3^((w.take i).count true)) ∧ 2^(m+5) ≤ 3^(w.count true)

def RowZero (B : ℕ) := 154 ≤ B ∧ B%144=10 ∧ Live (4*B-1)

noncomputable def rowZeroBand (L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^L) (2^(L+1))).filter RowZero

private theorem word_live {w : List Bool} {m n : ℕ}
    (word : bits m n=w) (den : Denominator m w)
    (pos : 0<n) (small : n<2^(m+5)) : Live n := by
  obtain ⟨_,_,prefixBound,last⟩ := den
  have pre (i : ℕ) (hi : i ≤ m) : n ≤ shortcutStep^[i] n := by
    have hg := prefixBound i hi
    rw [←word,prefix_count hi] at hg
    have bound := shortcutSlope_mul_le_shortcutIterate i n
    rw [shortcutSlope_eq_three_pow] at bound
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right n hg).trans bound) (by positivity)
  have reserve : 2^5*n ≤ shortcutStep^[m] n := by
    rw [←word,bits_count,pow_add] at last
    have bound := shortcutSlope_mul_le_shortcutIterate m n
    rw [shortcutSlope_eq_three_pow] at bound
    have scaled := (Nat.mul_le_mul_right n last).trans bound
    rw [Nat.mul_assoc] at scaled
    exact Nat.le_of_mul_le_mul_left scaled (by positivity)
  refine ⟨pos,?_⟩
  intro i hi
  by_cases early : i ≤ m
  · exact pre i early
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge early)
  have hlog := (Nat.log2_lt pos.ne').mpr small
  have clock : d ≤ 5 := by omega
  have tail := FullHorizonShare.halving d (shortcutStep^[m] n)
  have scale := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) clock
  have scaled := (Nat.mul_le_mul_right n scale).trans (reserve.trans tail)
  rw [Nat.add_comm,iterate_add_apply]
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

theorem lift_word {m : ℕ} (large : 6 ≤ m) {w : List Bool} (den : Denominator m w) :
    ∃ B ∈ rowZeroBand (m+2), bits m (4*B-1)=w := by
  classical
  obtain ⟨r,bound,hit⟩ := realizes w
  rw [den.1] at bound hit
  let D := (2:ℕ)^m
  have dp : 0<D := by dsimp [D]; positivity
  have cop : Nat.Coprime D 9 := (by decide : Nat.Coprime 2 9).pow_left m
  let z := Nat.chineseRemainder cop r 3
  let n := z.val + D*18
  have zsmall : z.val<D*9 := Nat.chineseRemainder_lt_mul cop r 3 dp.ne' (by decide)
  have rn : n ≡ r [MOD D] := by
    dsimp only [n]
    calc
      z.val+D*18 ≡ z.val+0 [MOD D] := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right D 18)).add_left _
      _ ≡ r [MOD D] := by simpa using z.prop.1
  have n9 : n%9=3 := by
    have zz := z.prop.2
    change z.val%9=3%9 at zz
    dsimp [n];omega
  have hitn : bits m n=w := by
    have eq : n%D=r := Eq.trans rn (Nat.mod_eq_of_lt bound)
    have e : parityCode m n=parityCode m r := by rw [←parityCode_mod_pow m n,eq]
    exact (bits_of_code e).trans hit
  have six := (take_bits (n:=n) large).symm.trans ((congrArg (List.take 6) hitn).trans den.2.1)
  have c6 := code_of_bits six
  have n64 : n%64=39 := (parityCode_eq_iff_mod_eq 6 _ ⟨39,by decide⟩ rfl n).mp c6
  let B := (n+1)/4
  have nform : n=39+64*(n/64) := by have e := Nat.mod_add_div n 64;omega
  have div9 : (n/64)%9=0 := by
    have mod : (39+64*(n/64))%9=3 := (congrArg (·%9) nform).symm.trans n9
    rw [Nat.add_mod,Nat.mul_mod] at mod
    norm_num at mod
    omega
  have idx := Nat.mod_add_div (n/64) 9
  have bp : B%144=10 := by dsimp [B];omega
  have physical : 4*B-1=n := by dsimp [B];omega
  have Dlarge : 64 ≤ D := (show (2:ℕ)^6 ≤ 2^m from Nat.pow_le_pow_right (by decide) large)
  have limits : D*18 ≤ n ∧ n<27*D := by dsimp [n];omega
  have blo : 2^(m+2) ≤ B := by dsimp [B];rw [pow_add];change D*4 ≤ _;omega
  have bhi : B<2^(m+2+1) := by dsimp [B];rw [pow_succ,pow_add];change _<D*4*2;omega
  have bl : 154 ≤ B := by omega
  have live := word_live hitn den (by omega) (by rw [pow_add];change n<D*32;omega)
  refine ⟨B,?_,by rwa [physical]⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_Ico.mpr ⟨blo,bhi⟩,bl,bp,physical ▸ live⟩

theorem denominator_count {m : ℕ} (large : 6 ≤ m) (ws : Finset (List Bool))
    (valid : ∀ w ∈ ws, Denominator m w) : ws.card ≤ (rowZeroBand (m+2)).card := by
  classical
  have sub : ws ⊆ (rowZeroBand (m+2)).image (fun B => bits m (4*B-1)) := by
    intro w hw
    obtain ⟨B,hB,hit⟩ := lift_word large (valid w hw)
    exact Finset.mem_image.mpr ⟨B,hB,hit⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end CollatzConjecture.RegistryRowZeroWordCount
